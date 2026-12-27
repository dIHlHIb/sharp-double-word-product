import Signs
namespace Product
open Binary
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
variable {N T G R O x a y b h e q j w A B : Int}

private theorem highPair (s : Scale N T G R O) (n : 64 ≤ N)
    (i : Input N G R x a) (k : Input N G R y b)
    (v : Region N G R x a y b h e q j w)
    (r : Narrow G R x a y b e q j w (err N x a y b))
    (c : Prices R G T A B)
    (hit : A*((x+a)*(y+b)) ≤ B*err N x a y b) :
    x=R+2*G ∧ y=R+2*G := by
  obtain ⟨la,lb,ua,ub,_,cost,_⟩ := signs s n i k v r
  have z := bigScale s n
  have xl := r.xl; have yl := r.yl
  have p : x+y < 2*R+6*G := by
    apply Int.lt_of_not_ge; intro t
    let d := 2*G-2*T-a-b
    have hd : 0 ≤ d := by unfold d; omega
    have lo : R*R+8*(R*G)-2*(G*G) - R*d ≤ (x+a)*(y+b) := by
      have f := Int.mul_nonneg (show 0 ≤ x+a-R by omega) (show 0 ≤ y+b-R by omega)
      rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (x+a) R] at f
      have j := Int.mul_le_mul_of_nonneg_left
        (show 2*R+8*G-2*T-d ≤ x+a+(y+b) by unfold d; omega) (Int.le_of_lt s.pu.pos)
      rw [Int.mul_sub,Int.mul_sub,Int.mul_add,Int.mul_left_comm R 2,Int.mul_left_comm R 8,
        Int.mul_left_comm R 2 T,show R*T=G*G by rw [←s.gu,Int.mul_right_comm,s.tg],
        Int.mul_add R (x+a)] at j
      omega
    have up : 2*err N x a y b + G*d ≤ 2*(5*(G*G)-4*(G*T)+T*T) := by
      have h₁ := Int.mul_le_mul_of_nonneg_left (show G ≤ 2*b by omega) (show 0 ≤ G-T-a by omega)
      have h₂ := Int.mul_le_mul_of_nonneg_right (show G ≤ 2*(G-T) by omega) (show 0 ≤ G-T-b by omega)
      have u : 2*(a*b)+G*d ≤ 2*((G-T)*(G-T)) := by
        rw [Int.mul_left_comm,Int.sub_mul (G-T) a b,Int.mul_comm (G-T-a) G] at h₁
        rw [Int.mul_assoc,Int.mul_sub (G-T) (G-T)] at h₂
        rw [show d=G-T-a+(G-T-b) by unfold d; omega,Int.mul_add]; omega
      rw [Int.sub_mul,Int.mul_sub G G T,Int.mul_sub T G T,Int.mul_comm T G] at u
      have := v.sum; have := r.jb; have := r.wb
      have := Int.mul_pos (show 0 < a by omega) (show 0 < b by omega)
      have := bounds (a*b); omega
    have l := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt c.pos)
    rw [Int.mul_sub,←Int.mul_assoc A R d] at l
    have u := Int.mul_le_mul_of_nonneg_left up (Int.le_of_lt c.den)
    rw [Int.mul_add,Int.mul_left_comm B 2,←Int.mul_assoc B G d,Int.mul_left_comm B 2] at u
    have j := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt c.cheap) hd
    rw [Int.mul_assoc] at j
    have := c.last; omega
  have gr := dc (by decide : (2:Int) ∣ 8) s.du
  have h₁ := Int.le_of_dvd (show 0 < R+4*G-x by omega)
    (Int.dvd_sub (Int.dvd_add gr (mult (by decide : (2:Int) ∣ 4) G)) i.gr)
  have h₂ := Int.le_of_dvd (show 0 < R+4*G-y by omega)
    (Int.dvd_sub (Int.dvd_add gr (mult (by decide : (2:Int) ∣ 4) G)) k.gr)
  omega

private theorem lows (s : Scale N T G R O) (n : 64 ≤ N)
    (i : Input N G R x a) (k : Input N G R y b)
    (v : Region N G R x a y b h e q j w)
    (r : Narrow G R x a y b e q j w (err N x a y b))
    (hx : x=R+2*G) (hy : y=R+2*G) :
    a=G-3*T ∧ b=G-T ∧ err N x a y b ≤ targetE G T := by
  obtain ⟨la,lb,ua,ub,fix,cost,jb,da,ql,jp⟩ := signs s n i k v r
  have hb := fix hx
  subst x y b
  have z := bigScale s n
  have c := liftScale s
  have gg := Int.mul_pos s.pg.pos s.pg.pos
  have gt := Int.mul_pos s.pg.pos s.pt.pos
  have rt : R*T=G*G := by rw [←s.gu,Int.mul_right_comm,s.tg]
  have rg := Int.mul_le_mul_of_nonneg_left z.2.2 (Int.le_of_lt s.pg.pos)
  have tg := Int.mul_le_mul_of_nonneg_left z.2.1 (Int.le_of_lt s.pg.pos)
  have rr := Int.mul_le_mul_of_nonneg_left z.2.2 (Int.le_of_lt s.pu.pos)
  rw [Int.mul_left_comm] at rg tg rr
  rw [Int.mul_comm R G] at rr
  have xy : (R+2*G)*(R+2*G) = R*R+4*(G*R)+4*(G*G) := by
    simp only [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm R 2,
      Int.mul_left_comm G 2,Int.mul_comm R G]; omega
  have xb : (R+2*G)*(G-T)=G*R+G*G-2*(G*T) := by
    rw [Int.add_mul,Int.mul_sub,Int.mul_assoc,Int.mul_sub,rt,Int.mul_comm R G]; omega
  have he : e=4*(G*G) := by
    have t := bin s.n c.pu.twice (scale_mul 2 c.uo) (x:=R*R+4*(G*R)+4*(G*G))
      (by omega) (by omega) (Int.dvd_add (dc (by decide : (2:Int) ∣ 8) c.do')
        (mult (by decide : (2:Int) ∣ 4) _)) (.inl (by omega))
    rw [v.exactE,←v.high,xy,t]; omega
  have hq : q=G*R := by
    rw [←v.cross,xb]
    exact bin s.n c.pg.twice (scale_mul 2 c.gu) (by omega) (by omega)
      (dc (by decide : (2:Int) ∣ 8) c.du) (.inl (by omega))
  have hj : j=2*(G*R)-2*(G*G) := by
    have jl := r.jl; have je := r.je; have high := r.high
    have dg := v.fmt.grid s.n c.pg.twice (by rw [scale_mul 2 c.gu]; omega)
    have d := Int.dvd_sub (dm (dc (by decide : (2:Int) ∣ 8) c.du) 2) dg
    have := Int.le_of_dvd (show 0 < 2*(G*R)-j by unfold mag at *; omega) d
    have := Int.le_of_dvd (show 0 < 4*(G*G)-(2*(G*R)-j) by unfold mag at *; omega)
      (Int.dvd_sub (mult (by decide : (2:Int) ∣ 4) _) d)
    unfold mag at *; omega
  have ju := r.jb
  have h₁ := bounds (j-a*(R+2*G)-q)
  have ha : a=G-3*T := by
    have non := Int.le_of_lt (show 0 < R+2*G by omega)
    have u : a < G-2*T := by
      apply Int.lt_of_mul_lt_mul_right _ non
      rw [Int.sub_mul,Int.mul_add G,Int.mul_assoc 2,Int.mul_add T,Int.mul_comm T R,rt,
        Int.mul_left_comm G 2,Int.mul_left_comm T 2,Int.mul_comm T G]
      omega
    have l : G-4*T < a := by
      apply Int.lt_of_mul_lt_mul_right _ non
      rw [Int.sub_mul,Int.mul_add,Int.mul_assoc 4,Int.mul_add T,Int.mul_comm T R,rt,
        Int.mul_left_comm G 2,Int.mul_left_comm T 2,Int.mul_comm T G]
      omega
    have d := Int.dvd_sub (base s.dg) da
    have := Int.le_of_dvd (show 0 < G-a-2*T by omega) (Int.dvd_sub d (double _))
    have := Int.le_of_dvd (show 0 < 4*T-(G-a) by omega) (Int.dvd_sub (times ..) d)
    omega
  refine ⟨ha,rfl,?_⟩
  have p := v.sum
  have f := r.wb
  have ay : a*(R+2*G)=G*R-G*G-6*(G*T) := by
    rw [ha,Int.sub_mul,Int.mul_add,Int.mul_assoc 3,Int.mul_add T,Int.mul_comm T R,rt,
      Int.mul_left_comm G 2,Int.mul_left_comm T 2,Int.mul_comm T G]; omega
  have ab : a*(G-T)=G*G-4*(G*T)+3*(T*T) := by
    rw [ha,Int.sub_mul,Int.mul_sub,Int.mul_assoc 3,Int.mul_sub,Int.mul_comm T G]; omega
  rw [ay,ab,hq,xb] at p
  have := Int.mul_pos s.pt.pos s.pt.pos
  unfold targetE
  unfold mag at p f
  omega

/-- Exact upper bound, and only the displayed ordered pair can attain it.
    The reference error and product use the same squared ticks as the run. -/
theorem maximum (p k : Nat) (hp : 6 ≤ p) :
    let N := radix p
    let T := radix k
    let G := N*T
    let R := N*G
    ∀ x a y b, Valid N x a → Valid N y b →
      R ≤ x → x < 2*R → R ≤ y → y < 2*R →
      let lhs := targetP R G T * err N x a y b
      let rhs := targetE G T * ((x+a)*(y+b))
      lhs ≤ rhs ∧ (lhs = rhs → x=R+2*G ∧ a=G-3*T ∧ y=R+2*G ∧ b=G-T) := by
  dsimp only
  intro x a y b vx vy xl xh yl yh
  have s := scales p k (by omega)
  have n : 64 ≤ radix p := radix_ge (k:=6) hp
  have i := input s xl xh vx
  have j := input s yl yh vy
  have c := prices s n
  obtain ⟨h,e,q,l,w,v⟩ := region s i j
  generalize ht : radix k = T at *
  generalize hg : radix p*T = G at *
  generalize hr : radix p*G = R at *
  by_cases hit : targetE G T*((x+a)*(y+b)) ≤ targetP R G T*err (radix p) x a y b
  · have r := narrow s n i j v c hit
    obtain ⟨hx,hy⟩ := highPair s n i j v r c hit
    obtain ⟨ha,hb,t⟩ := lows s n i j v r hx hy
    refine ⟨?_,fun _ => ⟨hx,ha,hy,hb⟩⟩
    rw [show (x+a)*(y+b) = targetP R G T by
      unfold targetP; congr 1 <;> omega,Int.mul_comm (targetE G T)]
    exact Int.mul_le_mul_of_nonneg_left t (Int.le_of_lt c.den)
  · omega

theorem six :
    targetP 4096 64 1 * err 64 4224 61 4224 63 =
    targetE 64 1 * ((4224+61)*(4224+63)) := by
  have v := witness 6 (by decide)
  have upper := maximum 6 0 (by decide) 4224 61 4224 63 v.1 v.2.1
    (by decide) (by decide) (by decide) (by decide)
  apply Int.le_antisymm upper.1
  rw [show err (radix 6) 4224 61 4224 63 = 5*4096-12*64+3 from v.2.2.2.1]
  decide
#print axioms maximum
#print axioms six
end Product
