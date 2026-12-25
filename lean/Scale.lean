import Fast
namespace Binary
set_option linter.unusedVariables false

/-- The tick is 2^(-3p-k) after binary scaling. k is arbitrary. -/
structure Scale (N T G U O : Int) : Prop where
  n : Prec N
  bits : N = 8 ∨ 16 ≤ N
  pt : Pow T
  pg : Pow G
  pu : Pow U
  po : Pow O
  tg : N*T = G
  gu : N*G = U
  uo : N*U = O
  dg : 8*T ∣ G
  du : 8*G ∣ U
  do' : 8*U ∣ O
  big : 16 ≤ N → 16*G ∣ U

variable {N T G U O a b c : Int}
def radix (k : Nat) : Int := ↑(2^k:Nat)
theorem pow_radix (k : Nat) : Pow (radix k) := ⟨k,rfl⟩
theorem radix_ge {k l : Nat} (h : k ≤ l) : radix k ≤ radix l :=
  Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) h)

theorem scales (p k : Nat) (h : 3 ≤ p) :
    Scale (radix p) (radix k) (radix p * radix k)
      (radix p * (radix p * radix k)) (radix p * (radix p * (radix p * radix k))) := by
  have b := pow_radix p
  have c := pow_radix k
  have l : 8 ≤ radix p := radix_ge (k:=3) h
  have r : 8 ∣ radix p := (pow_radix 3).dvd b l
  refine ⟨⟨l,Int.dvd_trans (by decide : (2:Int) ∣ 8) r⟩, ?_, c,b.mul c,b.mul (b.mul c),
      b.mul (b.mul (b.mul c)),rfl,rfl,rfl,factor r,factor r,factor r,fun v =>
        factor ((pow_radix 4).dvd b v)⟩
  by_cases a : p = 3
  · left; subst p; rfl
  · right; exact radix_ge (k:=4) (by omega)

theorem Scale.sizes (s : Scale N T G U O) :
    0 < T ∧ 8*T ≤ G ∧ 8*G ≤ U ∧ 8*U ≤ O := by
  exact ⟨s.pt.pos,Int.le_of_dvd s.pg.pos s.dg,Int.le_of_dvd s.pu.pos s.du,
    Int.le_of_dvd s.po.pos s.do'⟩
theorem Scale.large (s : Scale N T G U O) (h : 16 ≤ N) :
    0 < T ∧ 16*T ≤ G ∧ 16*G ≤ U ∧ 16*U ≤ O := by
  have l := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt s.pt.pos)
  have r := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt s.pu.pos)
  rw [s.tg] at l
  rw [s.uo] at r
  exact ⟨s.pt.pos,l,Int.le_of_dvd s.pu.pos (s.big h),r⟩
theorem Scale.three (s : Scale N T G U O) (h : N = 8) :
    0 < T ∧ G = 8*T ∧ U = 8*G ∧ O = 8*U := by
  exact ⟨s.pt.pos, by rw [←s.tg,h],by rw [←s.gu,h],by rw [←s.uo,h]⟩

theorem mult {i j : Int} (h : i ∣ j) (a : Int) : i*a ∣ j*a := factor h
theorem dc {i j : Int} (h : i ∣ j) {a b : Int} (v : j*a ∣ b) : i*a ∣ b :=
  Int.dvd_trans (factor h) v
theorem base {i a b : Int} (v : i*a ∣ b) : a ∣ b := Int.dvd_trans (times ..) v
theorem dm (v : a ∣ b) (i : Int) : a ∣ i*b := Int.dvd_trans v (times ..)
theorem chain {i : Int} (v : a ∣ b) (w : i*b ∣ c) : a ∣ c := Int.dvd_trans v (base w)
theorem absD (v : a ∣ b) : a ∣ mag b := by
  cases (bounds b).2.2.2 with
  | inl h => rw [h]; exact v
  | inr h => rw [h]; exact Int.dvd_neg.mpr v
theorem ofAbsD (v : a ∣ mag b) : a ∣ b := by
  cases (bounds b).2.2.2 with
  | inl h => rw [h] at v; exact v
  | inr h => rw [h] at v; exact Int.dvd_neg.mp v

theorem p4 (v : Pow a) : Pow (4*a) := by
  rw [show 4*a = 2*(2*a) by omega]; exact v.twice.twice
theorem p8 (v : Pow a) : Pow (8*a) := by
  rw [show 8*a = 2*(4*a) by omega]; exact (p4 v).twice
theorem p16 (v : Pow a) : Pow (16*a) := by
  rw [show 16*a = 2*(8*a) by omega]; exact (p8 v).twice
theorem scale_mul (k : Int) (v : N*a = b) : N*(k*a) = k*b := by
  rw [Int.mul_left_comm,v]

theorem bin (n : Prec N) (p : Pow a) (v : N*a = b)
    {x y : Int} (l : b ≤ 2*x) (r : x < b) (g : a ∣ y)
    (k : (-a < 2*(x-y) ∧ 2*(x-y) < a) ∨
      (-a ≤ 2*(x-y) ∧ 2*(x-y) ≤ a ∧ 2*a ∣ y)) :
    rn N x = y := by
  have := Int.mul_pos n.pos p.pos
  apply at_cell n p (by unfold mag; omega) (by unfold mag; omega)
  refine ⟨g,?_⟩
  by_cases u : 2*mag (x-y) < a
  · exact .inl u
  · exact .inr ⟨by unfold mag at *; omega, (k.resolve_left (by unfold mag at *; omega)).2.2⟩

theorem bound (n : Prec N) (p : Pow a) (v : N*a = b) {x : Int} (h : mag x ≤ b) :
    2*mag (x-rn N x) ≤ a ∧ mag (rn N x) ≤ b := by
  refine ⟨error n p (by omega),?_⟩
  rw [mag_rn n]
  apply rn_le n _ h
  rw [← v]
  exact ⟨a,p,times .., by have := Int.mul_pos n.pos p.pos; unfold mag; omega⟩

theorem low (n : Prec N) (p : Pow a) (v : N*a = b) {x t : Int}
    (r : rn N (x+t) = x) (h : mag x < b) : 2*mag t ≤ a := by
  have w : Word N b := by
    rw [← v]
    exact ⟨a,p,times ..,by have := Int.mul_pos n.pos p.pos; unfold mag; omega⟩
  have j := bounds x
  have z : mag (x+t) ≤ b := by
    by_cases l : b ≤ x+t
    · have := le_rn n w l; omega
    by_cases k : x+t ≤ -b
    · have := rn_le n w.neg k; omega
    unfold mag; omega
  have f := (bound n p v z).1
  rw [r,show x+t-x=t by omega] at f
  exact f
end Binary
