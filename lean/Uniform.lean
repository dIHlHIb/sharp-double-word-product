import Region
namespace Product
open Binary
set_option linter.unusedVariables false
variable {N T G R O x a y b h e q j w : Int}

theorem Region.sum (v : Region N G R x a y b h e q j w) :
    err N x a y b ≤ mag (q-x*b)+mag (j-a*y-q)+mag (w-e-j)+mag (a*b) := by
  rw [v.result]
  have := bounds (q-x*b); have := bounds (j-a*y-q)
  have := bounds (w-e-j); have := bounds (a*b)
  have := bounds ((q-x*b)+(j-a*y-q)+(w-e-j)-a*b)
  omega

theorem Region.cut (s : Scale N T G R O) (i : Input N G R x a) (k : Input N G R y b)
    (v : Region N G R x a y b h e q j w) (t : x*y ≤ 2*(R*R)) :
    err N x a y b ≤ 5*(G*G) ∧
    (x = R ∨ y = R ∨ 2*(G*R) ≤ mag j ∨ mag (e+j) ≤ 2*(G*R) → err N x a y b ≤ 4*(G*G)) := by
  have z := s.sizes
  have c := liftScale s; have r := c.sizes
  have xl := i.lo; have yl := k.lo
  have xp : 0 ≤ x := by omega
  have xy := Int.mul_le_mul xl yl (Int.le_of_lt s.pu.pos) xp
  have u : x+y ≤ 3*R := by
    have f := Int.mul_nonneg (show 0 ≤ x-R by omega) (show 0 ≤ y-R by omega)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm R y] at f
    apply Int.le_of_mul_le_mul_right _ s.pu.pos
    rw [Int.add_mul,Int.mul_assoc]; omega
  have a' := Int.mul_le_mul_of_nonneg_right u (Int.le_of_lt s.pg.pos)
  rw [Int.add_mul,Int.mul_assoc,Int.mul_comm R G] at a'
  have p := v.qx; have d := v.ay
  have l : mag (a*y+q) ≤ 3*(G*R) := by
    have := bounds (a*y); have := bounds q; unfold mag; omega
  have bj : mag j ≤ 3*(G*R) := by
    rw [←v.norm,mag_rn c.n]
    exact rn_le c.n ⟨_,p4 c.pg,dm (dc (by decide : (4:Int) ∣ 8) c.du) 3,
      by rw [scale_mul 4 c.gu]; unfold mag; omega⟩ l
  have he := (bound c.n c.pu.twice (scale_mul 2 c.uo) (x:=x*y) (by unfold mag; omega)).1
  rw [v.high,←v.exactE] at he
  have ej : mag (e+j) ≤ 4*(G*R) := by have := bounds e; have := bounds j; unfold mag; omega
  have eq := v.eq; have ej' := v.ej; have ab := v.low; have sum := v.sum
  have done (m : w=e+j) : err N x a y b ≤ 5*(G*G) ∧
      (x = R ∨ y = R ∨ 2*(G*R) ≤ mag j ∨ mag (e+j) ≤ 2*(G*R) → err N x a y b ≤ 4*(G*G)) := by
    rw [show w-e-j=0 by omega,show mag 0=0 by rfl] at sum; omega
  by_cases hh : x=R ∨ y=R
  · have f : Word N (x*y) := by
      cases hh with
      | inl l =>
        have a := rounded s.n (y+b); rw [k.valid] at a
        rw [l,Int.mul_comm]; exact shifted s.pu a
      | inr l =>
        have a := rounded s.n (x+a); rw [i.valid] at a
        rw [l]; exact shifted s.pu a
    apply done
    rw [←v.last,v.exactE,←v.high,f.fix s.n,Int.sub_self,Int.zero_add,v.fmt.fix s.n]
  by_cases j0 : 2*(G*R) ≤ mag j
  · have j4 := v.fmt.grid c.n (p4 c.pg) (by rw [scale_mul 4 c.gu]; omega)
    have f : Word N (e+j) := ⟨_,p4 c.pg,Int.dvd_add v.grid j4,by rw [scale_mul 4 c.gu]; omega⟩
    exact done (v.last.symm.trans (f.fix c.n))
  have low' := Binary.low c.n c.pg.twice (scale_mul 2 c.gu) (x:=j) (t:=a*y+q-j)
    (by rw [show j+(a*y+q-j)=a*y+q by omega,v.norm]) (by omega)
  have bj' : mag (j-a*y-q) ≤ G*G := by have := bounds (a*y+q-j); unfold mag; omega
  have step' := (bound c.n (p4 c.pg) (scale_mul 4 c.gu) ej).1
  rw [v.last] at step'
  have ew : mag (w-e-j) ≤ 2*(G*G) := by have := bounds (e+j-w); unfold mag; omega
  refine ⟨by omega,?_⟩
  intro t'
  have small' := (bound c.n c.pg.twice (scale_mul 2 c.gu) (x:=e+j) (by omega)).1
  rw [v.last] at small'
  have := bounds (e+j-w); have := bounds (w-e-j); omega

theorem uniform (s : Scale N T G R O) (vx : Valid N x a) (vy : Valid N y b)
    (lx : R ≤ x) (ux : x < 2*R) (ly : R ≤ y) (uy : y < 2*R) :
    err N x a y b * N*N < 5*((x+a)*(y+b)) := by
  have i := input s lx ux vx; have k := input s ly uy vy
  obtain ⟨h,e,q,j,w,v⟩ := region s i k
  have z := s.sizes
  have c := liftScale s; have sz := c.sizes
  have u := i.sum; have l := k.sum
  have gy := k.gap; have gx := i.gap
  have gp := s.pg.pos
  have eq : G*G*N*N = R*R := by rw [←s.gu]; simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have step (m : Int) (e : err N x a y b ≤ m*(G*G)) : err N x a y b*N*N ≤ m*(R*R) := by
    have r := Int.le_of_lt s.n.pos
    have f := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right e r) r
    rw [Int.mul_assoc m,Int.mul_assoc m,eq] at f
    exact f
  by_cases hi : x*y ≤ 2*(R*R)
  · have tt := Region.cut s i k v hi
    by_cases t : x=R ∨ y=R
    · have := step 4 (tt.2 (by omega))
      have m := Int.mul_le_mul (show 15*R ≤ 16*(x+a) by omega)
        (show 15*R ≤ 16*(y+b) by omega) (by omega) (by omega)
      rw [Int.mul_assoc,Int.mul_left_comm R 15,Int.mul_assoc 16,Int.mul_left_comm (x+a) 16] at m
      omega
    have := step 5 tt.1
    have hx := i.low; have hy := k.low; have := bounds a; have := bounds b
    have w := Int.mul_lt_mul_of_pos_right (show R < x+a by omega) s.pu.pos
    have v' := Int.mul_le_mul_of_nonneg_left (show R ≤ y+b by omega) (by omega : 0 ≤ x+a)
    omega
  have ne : x ≠ R ∧ y ≠ R := by
    have a := Int.mul_lt_mul_of_pos_right ux s.pu.pos
    have b := Int.mul_lt_mul_of_pos_left uy s.pu.pos
    rw [Int.mul_assoc] at a; rw [Int.mul_left_comm] at b
    constructor
    · intro f; rw [f] at hi; omega
    · intro f; rw [f] at hi; omega
  have bound' := step 8 (by
    have := v.sum; have := v.eq; have := v.ej; have := v.ew; have := v.low; omega)
  have ha := i.low; have hb := k.low; have := bounds a; have := bounds b
  have m := Int.mul_le_mul (show 9*x ≤ 10*(x+a) by omega)
    (show 9*y ≤ 10*(y+b) by omega) (by omega) (by omega)
  rw [Int.mul_assoc,Int.mul_left_comm x 9,Int.mul_assoc 10,Int.mul_left_comm (x+a) 10] at m
  omega
#print axioms uniform
end Product

namespace Product
open Binary
/-- The upper half of uniform sharpness. The tick is arbitrary within
each operand's binade and the product uses the squared tick. -/
theorem upperFive (p k : Nat) (hp : 3 ≤ p) :
    let N := radix p
    let R := N*(N*radix k)
    ∀ x a y b : Int, Valid N x a → Valid N y b →
      R ≤ x → x < 2*R → R ≤ y → y < 2*R →
      err N x a y b * N*N < 5*((x+a)*(y+b)) := by
  dsimp only
  intro x a y b
  exact uniform (scales p k hp)

#print axioms upperFive
end Product
