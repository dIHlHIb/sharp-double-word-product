import Compare
namespace Product
open Binary
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
variable {N T G R O x a y b h e q j w A B : Int}

structure Narrow (G R x a y b e q j w E : Int) : Prop where
  xl : R+2*G ≤ x
  yl : R+2*G ≤ y
  near : x+y < 2*R+11*G
  je : G*R < mag j
  jl : mag j < 2*(G*R)
  high : 2*(G*R) < mag (e+j)
  jb : mag (j-a*y-q) ≤ G*G
  wb : mag (w-e-j) ≤ 2*(G*G)
  costly : 9*(G*G) < 2*E
  extra : R+8*G ≤ x → 39*(G*G) < 8*E

private theorem floorProduct (s : Scale N T G R O)
    (i : Input N G R x a) (k : Input N G R y b) (hi : 2*(R*R) < x*y) :
    2*((R-G)*(R-G)) ≤ (x+a)*(y+b) := by
  have z := s.sizes
  have f {x a} (i : Input N G R x a) : (R-G)*x ≤ R*(x+a) := by
    have := Int.mul_le_mul_of_nonneg_left i.lo (Int.le_of_lt s.pg.pos)
    have j := i.low; have := bounds a
    have m := Int.mul_le_mul_of_nonneg_left (show -G ≤ a by omega) (Int.le_of_lt s.pu.pos)
    rw [Int.mul_neg,Int.mul_comm R G] at m
    rw [Int.sub_mul,Int.mul_add]; omega
  have u := Int.mul_le_mul (f i) (f k)
    (Int.mul_nonneg (by omega) (Int.le_trans (Int.le_of_lt s.pu.pos) k.lo))
    (Int.mul_nonneg (by omega) (by have := i.sum; omega))
  have p := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hi)
    (Int.mul_nonneg (show 0 ≤ R-G by omega) (show 0 ≤ R-G by omega))
  apply Int.le_of_mul_le_mul_right _ (Int.mul_pos s.pu.pos s.pu.pos)
  rw [Int.mul_assoc, Int.mul_left_comm x,Int.mul_assoc R,Int.mul_left_comm (x+a)] at u
  rw [Int.mul_left_comm _ 2,Int.mul_assoc,Int.mul_assoc] at p
  rw [Int.mul_assoc 2,Int.mul_assoc (R-G),Int.mul_comm ((x+a)*(y+b)),Int.mul_assoc R]
  omega

theorem narrow (s : Scale N T G R O) (n : 64 ≤ N) (i : Input N G R x a)
    (k : Input N G R y b) (v : Region N G R x a y b h e q j w)
    (c : Prices R G T A B)
    (hit : A*((x+a)*(y+b)) ≤ B*err N x a y b) :
    Narrow G R x a y b e q j w (err N x a y b) := by
  have z := bigScale s n
  have xl := i.lo; have yl := k.lo
  have al := i.low; have bl := k.low; have := bounds a; have := bounds b
  have u := c.first
  have ap := Int.le_of_lt c.pos; have bp := Int.le_of_lt c.den
  have hi : x*y ≤ 2*(R*R) := by
    apply Int.le_of_not_gt
    intro hh
    have r := Int.mul_le_mul_of_nonneg_left (floorProduct s i k hh) ap
    have t := Int.mul_le_mul_of_nonneg_left
      (show err N x a y b ≤ 8*(G*G) by
        have := v.sum; have := v.eq; have := v.ej; have := v.ew; have := v.low; omega) bp
    rw [Int.mul_left_comm] at r t
    omega
  have f := v.cut s i k hi
  have d : ¬ (x = R ∨ y = R ∨ 2*(G*R) ≤ mag j ∨ mag (e+j) ≤ 2*(G*R)) := by
    intro l
    have r := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul (show R-G ≤ x+a by omega)
      (show R-G ≤ y+b by omega) (by omega) (by omega)) ap
    have t := Int.mul_le_mul_of_nonneg_left (f.2 l) bp
    rw [Int.mul_left_comm] at t
    omega
  have x' := i.gap; have y' := k.gap
  have cheap := Int.mul_le_mul_of_nonneg_left f.1 bp
  rw [Int.mul_left_comm] at cheap
  have l : (x+a)*(y+b) < R*R+9*(R*G) := by
    have := c.third
    exact Int.lt_of_mul_lt_mul_left (by omega) ap
  have m := Int.mul_nonneg (show 0 ≤ x+a-R by omega) (show 0 ≤ y+b-R by omega)
  rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (x+a) R] at m
  have near : x+y < 2*R+11*G := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt s.pu.pos)
    have j := Int.mul_le_mul_of_nonneg_left (show x+y-2*G ≤ (x+a)+(y+b) by omega)
      (Int.le_of_lt s.pu.pos)
    rw [Int.mul_sub,Int.mul_left_comm R 2,Int.mul_add R (x+a)] at j
    rw [Int.mul_add R (2*R),Int.mul_left_comm R 2,Int.mul_left_comm R 11]
    omega
  have c' := liftScale s
  have xy := Int.mul_le_mul xl yl (by omega) (by omega)
  have he := (bound s.n c'.pu.twice (scale_mul 2 c'.uo) (x:=x*y) (by
    have := Int.mul_pos s.pu.pos s.pu.pos; unfold mag; omega)).1
  rw [v.high,←v.exactE] at he
  have := bounds e; have := bounds j
  refine ⟨by omega,by omega,near,by unfold mag at *; omega,by omega,by omega,?_,?_,?_,?_⟩
  · have j' := Binary.low c'.n c'.pg.twice (scale_mul 2 c'.gu) (x:=j) (t:=a*y+q-j)
      (by rw [show j+(a*y+q-j)=a*y+q by omega,v.norm]) (by omega)
    unfold mag at *; omega
  · have t := (bound s.n (p4 c'.pg) (scale_mul 4 c'.gu) (x:=e+j)
      (by unfold mag at *; omega)).1
    rw [v.last] at t
    unfold mag at *; omega
  · have r := Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul (show R+G ≤ x+a by omega)
      (show R+G ≤ y+b by omega) (by omega) (by omega)) ap
    have := c.second
    apply Int.lt_of_mul_lt_mul_left _ bp
    rw [Int.mul_left_comm B 9,Int.mul_left_comm B 2]; omega
  · intro hx
    have r := Int.mul_le_mul (show R+7*G ≤ x+a by omega) (show R+G ≤ y+b by omega)
      (by omega) (by omega)
    rw [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_add G,Int.mul_comm G R] at r
    have p := Int.mul_pos s.pg.pos s.pg.pos
    have t := Int.mul_le_mul_of_nonneg_left (show R*R+8*(R*G) ≤ (x+a)*(y+b) by omega) ap
    have := c.fourth
    apply Int.lt_of_mul_lt_mul_left _ bp
    rw [Int.mul_left_comm B 39,Int.mul_left_comm B 8]; omega
