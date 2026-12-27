import Limit
namespace Product
open Binary
set_option linter.unusedVariables false
variable {N T G R O x a y b : Int}

theorem liftScale (s : Scale N T G R O) :
    Scale N (T*G) (G*G) (G*R) (R*R) := by
  have e : R*G = G*R := Int.mul_comm ..
  have m : 8*(G*R) ∣ R*R := by rw [←Int.mul_assoc]; exact factor s.du
  refine ⟨s.n,s.bits,s.pt.mul s.pg,s.pg.mul s.pg,s.pg.mul s.pu,s.pu.mul s.pu,
    by rw [←Int.mul_assoc,s.tg],by rw [←Int.mul_assoc,s.gu,e],
    by rw [←Int.mul_assoc,s.gu],?_,?_,m,?_⟩
  · rw [←Int.mul_assoc]; exact factor s.dg
  · rw [←Int.mul_assoc,←e]; exact factor s.du
  · intro h; rw [←Int.mul_assoc,←e]; exact factor (s.big h)
theorem magMul (x : Int) {y : Int} (hy : 0 ≤ y) : mag (x*y) = mag x*y := by
  by_cases h : 0 ≤ x
  · rw [show mag (x*y) = x*y by have := Int.mul_nonneg h hy; unfold mag; omega,
        show mag x=x by unfold mag; omega]
  · have := Int.mul_le_mul_of_nonneg_right (by omega : x ≤ 0) hy
    rw [Int.zero_mul] at this
    rw [show mag x = -x by unfold mag; omega,Int.neg_mul]
    unfold mag; omega

structure Input (N G R x a : Int) : Prop where
  lo : R ≤ x
  hi : x ≤ 2*R-2*G
  gr : 2*G ∣ x
  low : mag a ≤ G
  fmt : Word N a
  valid : rn N (x+a) = x
  sum : 2*R-G ≤ 2*(x+a)
  gap : x = R ∨ R+2*G ≤ x

theorem input (s : Scale N T G R O) (xl : R ≤ x) (xu : x < 2*R)
    (v : Valid N x a) : Input N G R x a := by
  have z := s.sizes
  have d := v.1.grid s.n s.pg.twice (by rw [scale_mul 2 s.gu]; unfold mag; omega)
  have dr := dc (by decide : (2:Int) ∣ 8) s.du
  have dx := Int.le_of_dvd (show 0 < 2*R-x by omega) (Int.dvd_sub (dm dr 2) d)
  have j := low s.n s.pg.twice (scale_mul 2 s.gu) v.2.2 (by unfold mag; omega)
  refine ⟨xl,by omega,d,by omega,v.2.1,v.2.2,?_,?_⟩
  · by_cases h : x+a ≥ R
    · omega
    have k := (bound s.n s.pg s.gu (x:=x+a) (by have := bounds a; unfold mag; omega)).1
    rw [v.2.2] at k; have := bounds (x+a-x); omega
  · by_cases h : x=R
    · exact .inl h
    have := Int.le_of_dvd (show 0 < x-R by omega) (Int.dvd_sub d dr); omega

theorem shifted (p : Pow G) (w : Word N x) : Word N (x*G) := by
  obtain ⟨d,k,l,h⟩ := w
  refine ⟨_,k.mul p,factor l,?_⟩
  rw [magMul _ (Int.le_of_lt p.pos),←Int.mul_assoc]
  exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt p.pos)

theorem mulGrid {c d : Int} (u : a ∣ b) (v : c ∣ d) : a*c ∣ b*d :=
  Int.dvd_trans (factor (c:=c) u) (by rw [Int.mul_comm b c,Int.mul_comm b d]; exact factor v)

structure Region (N G R x a y b h e q j w : Int) : Prop where
  result : err N x a y b = mag ((q-x*b)+(j-a*y-q)+(w-e-j)-a*b)
  exactE : e = x*y-h
  he : mag e ≤ 2*(G*R)
  grid : 4*(G*G) ∣ e
  eq : mag (q-x*b) ≤ G*G
  ej : mag (j-a*y-q) ≤ 2*(G*G)
  ew : mag (w-e-j) ≤ 4*(G*G)
  low : mag (a*b) ≤ G*G
  qx : mag q ≤ x*G
  ay : mag (a*y) ≤ y*G
  fmt : Word N j
  norm : rn N (a*y+q) = j
  last : rn N (e+j) = w
  high : rn N (x*y) = h
  cross : rn N (x*b) = q

theorem region (s : Scale N T G R O) (i : Input N G R x a) (k : Input N G R y b) :
    ∃ h e q j w, Region N G R x a y b h e q j w := by
  have z := s.sizes
  have c := liftScale s
  have sz := c.sizes
  have xl := i.lo; have yl := k.lo; have xu := i.hi; have yu := k.hi
  have xp : 0 ≤ x := by omega
  have yp : 0 ≤ y := by omega
  have xy := Int.mul_le_mul xl yl (Int.le_of_lt s.pu.pos) xp
  have up := Int.mul_le_mul (show x ≤ 2*R by omega) (show y ≤ 2*R by omega) yp (by omega)
  rw [Int.mul_assoc,Int.mul_left_comm R 2] at up
  let h := rn N (x*y)
  let e := x*y-h
  let q := rn N (x*b)
  let j := rn N (a*y+q)
  let w := rn N (e+j)
  have he : mag e ≤ 2*(G*R) := by
    have t := (bound c.n (p4 c.pu) (scale_mul 4 c.uo)
      (x:=x*y) (by unfold mag; omega)).1
    unfold e h; omega
  have dxy : 4*(G*G) ∣ x*y := by
    rw [show 4*(G*G)=2*G*(2*G) by rw [Int.mul_assoc,Int.mul_left_comm G 2]; omega]
    exact mulGrid i.gr k.gr
  have de := Int.dvd_sub dxy (round_grid s.n (p4 c.pg) dxy)
  have we : Word N e := ⟨_,p4 c.pg,de,by rw [scale_mul 4 c.gu]; omega⟩
  have wr : Word N (R*R) := ⟨_,c.pu,base c.do',by rw [c.uo]; unfold mag; omega⟩
  have lh : R*R ≤ h := le_rn s.n wr xy
  have gl := Int.le_of_lt s.pg.pos
  have xg := Int.mul_le_mul_of_nonneg_right (show x ≤ 2*R by omega) gl
  have yg := Int.mul_le_mul_of_nonneg_right (show y ≤ 2*R by omega) gl
  rw [Int.mul_assoc,Int.mul_comm R G] at xg yg
  have xw : Word N x := by have := rounded s.n (x+a); rw [i.valid] at this; exact this
  have xb : mag (x*b) ≤ x*G := by
    rw [Int.mul_comm x b,magMul b xp,Int.mul_comm x G]
    exact Int.mul_le_mul_of_nonneg_right k.low xp
  have ay : mag (a*y) ≤ y*G := by rw [magMul a yp,Int.mul_comm y G]; exact Int.mul_le_mul_of_nonneg_right i.low yp
  have qx : mag q ≤ x*G := by unfold q; rw [mag_rn s.n]; exact rn_le s.n (shifted s.pg xw) xb
  have eq : mag (q-x*b) ≤ G*G := by
    have t := (bound s.n c.pg.twice (scale_mul 2 c.gu) (Int.le_trans xb xg)).1
    change 2*mag (x*b-q) ≤ _ at t
    have := bounds (x*b-q); unfold mag; omega
  have ej := bound s.n (p4 c.pg) (scale_mul 4 c.gu) (x:=a*y+q)
    (by have := bounds (a*y); have := bounds q; unfold mag; omega)
  change 2*mag (a*y+q-j) ≤ 4*(G*G) ∧ mag j ≤ 4*(G*R) at ej
  have val : mag (e+j) ≤ 6*(G*R) := by have := bounds e; have := bounds j; unfold mag; omega
  have ew : 2*mag (e+j-w) ≤ 8*(G*G) :=
    (bound s.n (p8 c.pg) (scale_mul 8 c.gu) (x:=e+j) (by omega)).1
  have bw : mag w ≤ 6*(G*R) := by
    unfold w; rw [mag_rn s.n]
    exact rn_le s.n ⟨_,p8 c.pg,dm c.du 6,by rw [scale_mul 8 c.gu]; unfold mag; omega⟩ val
  have fo := fast_sum s.n (show Word N h from rounded s.n _) (show Word N w from rounded s.n _)
    (by have := bounds h; omega)
  refine ⟨h,e,q,j,w,?_,rfl,he,de,eq,?_,?_,?_,qx,ay,rounded s.n _,rfl,rfl,rfl,rfl⟩
  · unfold err run; dsimp only
    change mag ((fast N h (rn N (rn N e+j))).1+(fast N h (rn N (rn N e+j))).2-_) = _
    rw [we.fix s.n,fo]
    congr 1; rw [Int.add_mul,Int.mul_add,Int.mul_add]; unfold e; omega
  · have := bounds (a*y+q-j); unfold mag; omega
  · have := bounds (e+j-w); unfold mag; omega
  · have l := Int.mul_le_mul i.low k.low (bounds b).1 gl
    by_cases f : 0 ≤ b
    · rw [magMul a f,←show mag b=b by unfold mag; omega]; exact l
    rw [show mag b= -b by unfold mag; omega,←magMul a (by omega : 0 ≤ -b),Int.mul_neg] at l
    have := bounds (-(a*b)); unfold mag; omega
#print axioms region
end Product
