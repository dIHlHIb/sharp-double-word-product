import Std
/-!
All integers in a calculation count ticks of a common 2^e, e : Int.
N = 2^p. The format test permits leading zero bits and the endpoint N
(which renormalizes). The tick may be chosen arbitrarily fine.
-/
namespace Binary

def mag (x : Int) : Int := x.natAbs
theorem bounds (x : Int) : 0 ≤ mag x ∧ -mag x ≤ x ∧ x ≤ mag x ∧
    (mag x = x ∨ mag x = -x) := by unfold mag; omega

def Pow (d : Int) := ∃ k : Nat, d = (↑(2^k : Nat) : Int)

theorem Pow.one : Pow 1 := ⟨0,rfl⟩
theorem Pow.pos {d} (h : Pow d) : 0 < d := by
  obtain ⟨k,rfl⟩ := h
  have : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  omega
theorem Pow.twice {d} (h : Pow d) : Pow (2*d) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k+1, by rw [Nat.pow_succ, Int.natCast_mul]; omega⟩
theorem Pow.mul {d e} (h : Pow d) (i : Pow e) : Pow (d*e) := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨l,rfl⟩ := i
  exact ⟨k+l, by rw [Nat.pow_add, Int.natCast_mul]⟩
theorem Pow.cases {a b} (ha : Pow a) (hb : Pow b) : a ∣ b ∨ 2*b ∣ a := by
  obtain ⟨k,rfl⟩ := ha
  obtain ⟨l,rfl⟩ := hb
  by_cases h : k ≤ l
  · left
    refine ⟨↑(2^(l-k):Nat), ?_⟩
    rw [← Int.natCast_mul, ← Nat.pow_add, Nat.add_sub_of_le h]
  · right
    refine ⟨↑(2^(k-(l+1)):Nat), ?_⟩
    have e : 2 * (↑(2^l:Nat):Int) = ↑(2^(l+1):Nat) := by
      rw [Nat.pow_succ, Int.natCast_mul]; omega
    rw [e, ← Int.natCast_mul, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
theorem Pow.dvd {a b} (ha : Pow a) (hb : Pow b) (h : a ≤ b) : a ∣ b := by
  cases ha.cases hb with
  | inl d => exact d
  | inr d => have := Int.le_of_dvd ha.pos d; have := hb.pos; omega

theorem small {x d : Int} (h : d ∣ x) (l : -d < x) (u : x < d) : x = 0 := by
  by_cases a : x > 0
  · have := Int.le_of_dvd a h; omega
  by_cases b : -x > 0
  · have := Int.le_of_dvd b (Int.dvd_neg.mpr h); omega
  omega

def Word (N x : Int) : Prop := ∃ d, Pow d ∧ d ∣ x ∧ mag x ≤ N*d

/-- Spacing above a binade boundary, in ticks. -/
def step (N t : Int) : Int :=
  if t < N then 1 else 2 * (↑(2^(t/N).toNat.log2 : Nat) : Int)

variable {N t x y d : Int}
theorem spacing (n : 0 < N) (_m : 0 ≤ t) :
    Pow (step N t) ∧ t < N * step N t ∧
    (step N t = 1 ∨ N * step N t ≤ 2*t) := by
  unfold step
  split
  · exact ⟨Pow.one, by omega, .inl rfl⟩
  · rename_i h
    have e := Int.ediv_add_emod t N
    have f := Int.emod_lt_of_pos t n
    have g := Int.emod_nonneg t (by omega : N ≠ 0)
    have q : t/N > 0 := by
      apply Classical.byContradiction; intro z
      have v := Int.mul_le_mul_of_nonneg_left (show t/N ≤ 0 by omega) (show 0 ≤ N by omega)
      rw [Int.mul_zero] at v
      omega
    let b : Int := ↑(2^(t/N).toNat.log2 : Nat)
    have lo : b ≤ t/N := by
      have := Nat.log2_self_le (show (t/N).toNat ≠ 0 by omega)
      unfold b; omega
    have hi : t/N + 1 ≤ 2*b := by
      have r := Nat.lt_log2_self (n:=(t/N).toNat)
      rw [Nat.pow_succ] at r
      unfold b; omega
    refine ⟨Pow.twice ⟨_,rfl⟩, ?_, .inr ?_⟩
    · have z := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ N by omega)
      rw [Int.mul_add,Int.mul_one] at z
      change t < N * (2*b)
      omega
    · have z := Int.mul_le_mul_of_nonneg_left lo (show 0 ≤ N by omega)
      change N * (2*b) ≤ _
      rw [Int.mul_left_comm]
      omega

/-- Round x on the d-grid, including for negative x (Euclidean division). -/
def quant (d x : Int) : Int :=
  if 2*(x%d) < d ∨ (2*(x%d) = d ∧ (x/d)%2 = 0)
  then d*(x/d) else d*(x/d+1)

def Cell (d x y : Int) : Prop :=
  d ∣ y ∧ (2*mag (x-y) < d ∨ (2*mag (x-y) = d ∧ 2*d ∣ y))

theorem cell (p : 0 < d) (x : Int) : Cell d x (quant d x) := by
  have e := Int.ediv_add_emod x d
  have f := Int.emod_lt_of_pos x p
  have g := Int.emod_nonneg x (by omega : d ≠ 0)
  unfold Cell quant
  split
  · rename_i h
    refine ⟨Int.dvd_mul_right _ _, ?_⟩
    have := bounds (x-d*(x/d))
    by_cases a : 2*(x%d) < d
    · left; omega
    · right
      refine ⟨by omega, (x/d)/2, ?_⟩
      rw [Int.mul_comm 2 d, Int.mul_assoc, show 2*(x/d/2) = x/d by omega]
  · rename_i h
    refine ⟨Int.dvd_mul_right _ _, ?_⟩
    rw [Int.mul_add, Int.mul_one]
    have := bounds (x-(d*(x/d)+d))
    by_cases a : 2*(x%d) > d
    · left; omega
    · right
      refine ⟨by omega, (x/d+1)/2, ?_⟩
      rw [Int.mul_comm 2 d, Int.mul_assoc, show 2*((x/d+1)/2) = x/d+1 by omega,
          Int.mul_add,Int.mul_one]

theorem Cell.unique {z} (pos : 0 < d) (h : Cell d x y) (k : Cell d x z) : y = z := by
  obtain ⟨a,b⟩ := h
  obtain ⟨c,e⟩ := k
  have l := bounds (x-y)
  have r := bounds (x-z)
  by_cases f : 2*mag (x-y) < d ∨ 2*mag (x-z) < d
  · have := small (Int.dvd_sub a c) (by omega) (by omega); omega
  · have := small (Int.dvd_sub (b.resolve_left (by omega)).2 (e.resolve_left (by omega)).2)
       (by omega) (by omega)
    omega

def rn (N x : Int) : Int := quant (step N (mag x)) x

structure Prec (N : Int) : Prop where
  big : 8 ≤ N
  even : 2 ∣ N
theorem Prec.pos (n : Prec N) : 0 < N := by have := n.big; omega

theorem factor {a b c : Int} (h : a ∣ b) : a*c ∣ b*c := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k, by rw [Int.mul_right_comm]⟩
theorem times (a b : Int) : a ∣ b*a := ⟨b,Int.mul_comm ..⟩
theorem double (a : Int) : a ∣ 2*a := times .. 

theorem Word.grid (w : Word N x) (n : Prec N) (p : Pow d)
    (h : N*d ≤ 2*mag x) : d ∣ x := by
  obtain ⟨k,q,u,v⟩ := w
  cases p.cases q with
  | inl e => exact Int.dvd_trans e u
  | inr e =>
    have i := Int.le_of_dvd p.pos e
    have j := Int.mul_le_mul_of_nonneg_left i (show 0 ≤ N from Int.le_of_lt n.pos)
    rw [Int.mul_left_comm] at j
    have de : d = 2*k := by
      have := Int.le_of_mul_le_mul_left (show N*d ≤ N*(2*k) by rw [Int.mul_left_comm]; omega) n.pos
      omega
    rw [de]
    have f := factor (c:=k) n.even
    have := bounds x
    by_cases a : x = N*k
    · rw [a]; exact f
    · rw [show x = -(N*k) by omega]; exact Int.dvd_neg.mpr f

theorem spec (n : Prec N) (x : Int) :
    Pow (step N (mag x)) ∧ mag x < N * step N (mag x) ∧
    (step N (mag x) = 1 ∨ N * step N (mag x) ≤ 2*mag x) ∧
    Cell (step N (mag x)) x (rn N x) := by
  obtain ⟨p,a,b⟩ := spacing n.pos (bounds x).1
  exact ⟨p,a,b,cell p.pos x⟩

theorem Word.fix (w : Word N x) (n : Prec N) : rn N x = x := by
  obtain ⟨p,_,l,c⟩ := spec n x
  apply c.unique p.pos
  refine ⟨?_, .inl ?_⟩
  · cases l with
    | inl h => rw [h]; exact Int.one_dvd _
    | inr h => exact w.grid n p h
  · have := bounds (x-x); have := p.pos; omega

theorem error (n : Prec N) (p : Pow d) (h : mag x ≤ N*d) :
    2*mag (x-rn N x) ≤ d := by
  obtain ⟨q,_,l,_,k⟩ := spec n x
  by_cases f : mag x = N*d
  · have u := bounds x
    have w : Word N x := by
      refine ⟨d,p,?_,h⟩
      cases u.2.2.2 with
      | inl z => rw [← z, f]; exact times ..
      | inr z => rw [← Int.dvd_neg,z.symm,f]; exact times ..
    rw [w.fix n]; have := bounds (x-x); have := p.pos; omega
  cases q.cases p with
  | inl v => have := Int.le_of_dvd p.pos v; omega
  | inr v =>
    have u := Int.le_of_dvd q.pos v
    have := p.pos
    have j := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt n.pos)
    rw [Int.mul_left_comm] at j
    omega

theorem round_grid (n : Prec N) (p : Pow d) (h : d ∣ x) : d ∣ rn N x := by
  obtain ⟨q,u,_,c⟩ := spec n x
  cases p.cases q with
  | inl v => exact Int.dvd_trans v c.1
  | inr v =>
    have t := Int.le_of_dvd p.pos v
    have := Int.mul_le_mul_of_nonneg_left (show step N (mag x) ≤ d by have := q.pos; omega)
        (Int.le_of_lt n.pos)
    rw [Word.fix ⟨d,p,h,by omega⟩ n]
    exact h

theorem quant_le {z} (h : Cell d x y) (v : d ∣ z) (k : x ≤ z) : y ≤ z := by
  obtain ⟨u,w⟩ := h
  have := bounds (x-y)
  by_cases f : y > z
  · have := Int.le_of_dvd (show 0 < y-z by omega) (Int.dvd_sub u v); omega
  omega
theorem quant_ge {z} (h : Cell d x y) (v : d ∣ z) (k : z ≤ x) : z ≤ y := by
  obtain ⟨u,w⟩ := h
  have := bounds (x-y)
  by_cases f : y < z
  · have := Int.le_of_dvd (show 0 < z-y by omega) (Int.dvd_sub v u); omega
  omega

theorem rounded (n : Prec N) (x : Int) : Word N (rn N x) := by
  obtain ⟨q,u,_,c⟩ := spec n x
  refine ⟨_,q,c.1,?_⟩
  have := bounds x
  have a := quant_le c (times (step N (mag x)) N) (by omega)
  have b := quant_ge c (Int.dvd_neg.mpr (times (step N (mag x)) N)) (by omega)
  have := bounds (rn N x); omega

theorem rn_neg (n : Prec N) (x : Int) : rn N (-x) = -rn N x := by
  obtain ⟨q,_,_,v⟩ := spec n (-x)
  rw [show mag (-x) = mag x by unfold mag; omega] at q v
  apply v.unique q.pos
  obtain ⟨a,b⟩ := (spec n x).2.2.2
  refine ⟨Int.dvd_neg.mpr a, ?_⟩
  rw [show mag (-x - -rn N x) = mag (x-rn N x) by unfold mag; omega, Int.dvd_neg]
  exact b

theorem in_binade (n : Prec N) (p : Pow d) (l : N*d ≤ 2*mag x) (h : mag x < N*d) :
    Cell d x (rn N x) := by
  obtain ⟨q,u,w,c⟩ := spec n x
  suffices step N (mag x) = d by rw [← this]; exact c
  have s := q.pos
  have t := p.pos
  apply Int.dvd_antisymm (by omega) (by omega)
  · cases q.cases p with
    | inl a => exact a
    | inr a =>
      have z := Int.le_of_dvd s a
      have := Int.mul_le_mul_of_nonneg_left (Int.le_of_dvd s a) (Int.le_of_lt n.pos)
      rw [Int.mul_left_comm] at this
      omega
  · cases p.cases q with
    | inl a => exact a
    | inr a =>
      have := Int.mul_le_mul_of_nonneg_left (Int.le_of_dvd t a) (Int.le_of_lt n.pos)
      rw [Int.mul_left_comm] at this
      omega

theorem at_cell (n : Prec N) (p : Pow d) (l : N*d ≤ 2*mag x) (h : mag x < N*d)
    (c : Cell d x y) : rn N x = y := (in_binade n p l h).unique p.pos c

theorem rn_zero (n : Prec N) : rn N 0 = 0 :=
  Word.fix ⟨1,Pow.one,Int.one_dvd _,by have := n.big; unfold mag; omega⟩ n

end Binary
