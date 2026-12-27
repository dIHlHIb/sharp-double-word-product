import Narrow
namespace Product
open Binary
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
variable {N T G R O x a y b h e q j w A B : Int}

private theorem sizesLow (s : Scale N T G R O) (i : Input N G R x a)
    (k : Input N G R y b) (v : Region N G R x a y b h e q j w)
    (r : Narrow G R x a y b e q j w (err N x a y b)) :
    G < 2*mag a ∧ G < 2*mag b ∧ G*R < mag (x*b) ∧
    G*G < 2*mag (q-x*b) ∧ (R+8*G ≤ x → 7*(G*G) < 8*mag (q-x*b)) := by
  have z := s.sizes
  have := v.sum; have := v.eq; have := v.low; have := r.jb; have := r.wb
  have := r.costly
  have u : mag (a*b) = mag a*mag b := by
    rcases (bounds b).2.2.2 with f|f
    · rw [f]; exact magMul a (by have := bounds b; omega)
    · rw [f,←magMul a (by have := bounds b; omega : 0 ≤ -b),Int.mul_neg]
      unfold mag; omega
  have p := Int.mul_le_mul_of_nonneg_left k.low (bounds a).1
  have l := Int.mul_le_mul_of_nonneg_right i.low (bounds b).1
  rw [Int.mul_comm (mag a) G] at p
  refine ⟨?_,?_,?_,by omega,fun hh => by have := r.extra hh; omega⟩
  · apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt s.pg.pos)
    rw [Int.mul_left_comm G 2]; omega
  · apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt s.pg.pos)
    rw [Int.mul_left_comm G 2]; omega
  · apply Int.lt_of_not_ge; intro h
    have c := liftScale s
    have j := (bound s.n c.pg c.gu h).1
    rw [v.cross] at j
    have := bounds (x*b-q); have := bounds (q-x*b); omega

private theorem crossCost (s : Scale N T G R O) (n : 64 ≤ N)
    (i : Input N G R x a) (k : Input N G R y b)
    (v : Region N G R x a y b h e q j w)
    (r : Narrow G R x a y b e q j w (err N x a y b)) :
    G-mag b ≥ T ∧ (x=R+2*G → mag b=G-T) ∧
    mag (x*b)-mag q = G*G-(x-R)*(G-mag b) ∧
    mag (q-x*b) ≤ G*G-2*(G*T) ∧
    (0 < b → q < x*b) ∧ (b < 0 → x*b < q) := by
  obtain ⟨_,bl,xb,cost,ex⟩ := sizesLow s i k v r
  have z := bigScale s n
  have c := liftScale s
  have xl := r.xl; have yl := r.yl; have near := r.near
  have rt : R*T = G*G := by rw [←s.gu,Int.mul_right_comm,s.tg]
  have g := Int.le_of_lt s.pg.pos
  have gt := Int.mul_le_mul_of_nonneg_left z.2.1 g
  rw [Int.mul_left_comm] at gt
  have gg := Int.mul_pos s.pg.pos s.pg.pos
  have gb := k.low
  have m : mag (x*b) = x*mag b := by
    rw [Int.mul_comm,magMul b (by omega),Int.mul_comm]
  have d : T ∣ G-mag b := Int.dvd_sub (base s.dg)
    (absD (k.fmt.grid s.n s.pt (by rw [s.tg]; omega)))
  have pos : T ≤ G-mag b := by
    by_cases t : mag b = G
    · have xw := rounded s.n (x+a); rw [i.valid] at xw
      have f : rn N (mag (x*b)) = mag (x*b) := by rw [m,t]; exact (shifted s.pg xw).fix s.n
      have b' := bounds (x*b)
      rcases b'.2.2.2 with u|u
      · rw [u,v.cross] at f; rw [f,Int.sub_self] at cost; simp [mag] at cost; omega
      · rw [u,rn_neg s.n,v.cross] at f
        rw [show q=x*b by omega,Int.sub_self] at cost; simp [mag] at cost; omega
    exact Int.le_of_dvd (by omega) d
  have gx := Int.dvd_sub i.gr (dc (by decide : (2:Int) ∣ 8) s.du)
  have top {u : Int} (t : x-R < u+2*G) (ht : 2*G ∣ u) : x-R ≤ u := by
    by_cases l : u < x-R
    · have := Int.le_of_dvd (by omega : 0 < x-R-u) (Int.dvd_sub gx ht); omega
    omega
  have loss {j : Int} (hh : x-R ≤ j*G) :
      (x-R)*(G-mag b) ≤ j*(j-1)*(G*T) := by
    have h' : G-mag b ≤ (j-1)*T := by
      apply Int.le_of_mul_le_mul_left _ s.pu.pos
      rw [Int.mul_sub R G,Int.mul_left_comm R (j-1),rt,Int.sub_mul,Int.one_mul,Int.mul_comm R G]
      have mm := Int.mul_le_mul_of_nonneg_right hh g
      rw [Int.sub_mul,Int.mul_assoc,Int.mul_comm x G,Int.mul_comm R G] at mm
      have vv := Int.mul_le_mul_of_nonneg_left gb (show 0 ≤ x-R by omega)
      rw [Int.sub_mul,Int.sub_mul,Int.mul_comm x G,Int.mul_comm R G] at vv
      have dv := Int.dvd_sub (times (G*G) j)
        (show G*G ∣ R*(G-mag b) by rw [←rt]; exact mulGrid (Int.dvd_refl R) d)
      rw [Int.mul_sub,Int.mul_comm R G] at dv
      have := Int.le_of_dvd (show 0 < j*(G*G)-(G*R-R*mag b) by omega) dv
      omega
    have f := Int.mul_le_mul hh h' (by omega) (by omega)
    rw [Int.mul_assoc,Int.mul_left_comm G (j-1),←Int.mul_assoc j] at f
    exact f
  have gr := Int.mul_pos s.pg.pos s.pu.pos
  have gg := Int.mul_pos s.pg.pos s.pg.pos
  have lower := Int.mul_le_mul (show 2*G ≤ x-R by omega) pos (by omega) (by omega)
  rw [Int.mul_assoc] at lower
  have lp := Int.mul_pos s.pg.pos s.pt.pos
  have lt : (x-R)*(G-mag b) < mag (q-x*b) := by
    by_cases hx : R+8*G ≤ x
    · have := loss (j:=8) (top (by omega) (mult (by decide : (2:Int) ∣ 8) _))
      have := ex hx; omega
    · have := loss (j:=6) (top (by omega) (mult (by decide : (2:Int) ∣ 6) _))
      omega
  have lq : G*R ≤ mag q := by
    rw [←v.cross,mag_rn s.n]
    exact le_rn s.n ⟨_,c.pg,base c.du,by rw [c.gu]; unfold mag; omega⟩ (by omega)
  have qg : G*G ∣ mag q := by
    rw [←v.cross]
    exact absD ((rounded s.n _).grid s.n c.pg (by rw [c.gu,v.cross]; omega))
  have eqm : mag (x*b) + (x-R)*(G-mag b) = x*G - R*(G-mag b) := by
    rw [m,Int.sub_mul,Int.mul_sub x]; omega
  have dv : G*G ∣ mag (x*b)+(x-R)*(G-mag b)-mag q := by
    rw [eqm]
    exact Int.dvd_sub (Int.dvd_sub (factor (base i.gr))
      (by rw [←rt]; exact mulGrid (Int.dvd_refl R) d)) qg
  have eq := v.eq
  have rr := Int.mul_le_mul_of_nonneg_left z.2.2 g
  rw [Int.mul_left_comm] at rr
  have sign := bounds (x*b); have := bounds q; have := bounds (q-x*b)
  have delta : mag (x*b)-mag q = G*G-(x-R)*(G-mag b) := by
    have right := Int.le_of_dvd (show 0 < 2*(G*G)-(mag (x*b)+(x-R)*(G-mag b)-mag q) by
      omega) (Int.dvd_sub (double _) dv)
    by_cases hq : mag q ≤ mag (x*b)
    · have := Int.le_of_dvd (show 0 < mag (x*b)+(x-R)*(G-mag b)-mag q by omega) dv
      omega
    · have := Int.le_of_dvd (show 0 < -(mag (x*b)+(x-R)*(G-mag b)-mag q) by omega)
        (Int.dvd_neg.mpr dv)
      omega
  refine ⟨pos,?_,delta,by omega,?_,?_⟩
  · intro hx
    have t := loss (j:=2) (by omega)
    rw [show x-R=2*G by omega,Int.mul_assoc] at t
    have := Int.le_of_mul_le_mul_left (show G*(G-mag b) ≤ G*T by omega) s.pg.pos
    omega
  · intro hb; have := Int.mul_pos (show 0 < x by omega) hb; omega
  · intro hb
    have := Int.mul_neg_of_pos_of_neg (show 0 < x by omega) hb
    omega

theorem signs (s : Scale N T G R O) (n : 64 ≤ N)
    (i : Input N G R x a) (k : Input N G R y b)
    (v : Region N G R x a y b h e q j w)
    (r : Narrow G R x a y b e q j w (err N x a y b)) :
    G < 2*a ∧ G < 2*b ∧ a ≤ G-T ∧ b ≤ G-T ∧
    (x=R+2*G → b=G-T) ∧ mag (q-x*b) ≤ G*G-2*(G*T) ∧
    G*G < 2*(a*y+q-j) ∧ T ∣ a ∧ G*R ≤ q ∧ 0 < j := by
  obtain ⟨al,bl,xb,_,_⟩ := sizesLow s i k v r
  obtain ⟨bm,fix,_,cost,up,dn⟩ := crossCost s n i k v r
  have z := bigScale s n
  have xl := r.xl; have yl := r.yl; have near := r.near
  have gg := Int.mul_pos s.pg.pos s.pg.pos
  have gr := Int.mul_pos s.pg.pos s.pu.pos
  have rr := Int.mul_le_mul_of_nonneg_left z.2.2 (Int.le_of_lt s.pg.pos)
  rw [Int.mul_left_comm] at rr
  have c := liftScale s
  have wgr : Word N (G*R) := ⟨_,c.pg,base c.du,by rw [c.gu]; unfold mag; omega⟩
  have lq : G*R ≤ mag q := by rw [←v.cross,mag_rn s.n]; exact le_rn s.n wgr (by omega)
  have jh := r.je; have jl := r.jl; have jb := r.jb
  have aq := v.ay; have qx := v.qx
  have m := Int.mul_le_mul_of_nonneg_right (show x ≤ R+9*G by omega) (Int.le_of_lt s.pg.pos)
  have l := Int.mul_le_mul_of_nonneg_right (show y ≤ R+9*G by omega) (Int.le_of_lt s.pg.pos)
  rw [Int.add_mul,Int.mul_assoc,Int.mul_comm R G] at m l
  have u := Int.mul_lt_mul_of_pos_right al (show 0 < y by omega)
  rw [Int.mul_assoc,←magMul a (by omega)] at u
  have u' := Int.mul_le_mul_of_nonneg_left (show R ≤ y by omega) (Int.le_of_lt s.pg.pos)
  have eq := v.eq; have wb := r.wb; have ab := v.low
  have high := r.costly; rw [v.result] at high
  have eq' : (q < x*b → 0 < a*b ∧ G*G < 2*(a*y+q-j)) ∧
      (x*b < q → a*b < 0) := by
    unfold mag at high eq jb wb ab
    omega
  have := bounds b; have := bounds a; have := bounds (a*y)
  have := bounds q; have := bounds j; have := bounds (q-x*b); have := bounds (j-a*y-q)
  have bp : 0 < b := by
    apply Int.lt_of_not_ge; intro hb
    have h' := eq'.2 (dn (by omega))
    have ap : 0 < a := by
      apply Int.lt_of_not_ge; intro ha
      have := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -b by omega)
      rw [Int.neg_mul_neg] at this; omega
    have := Int.mul_pos ap (show 0 < y by omega)
    have neg := Int.mul_neg_of_pos_of_neg (show 0 < x by omega) (show b < 0 by omega)
    omega
  have f := eq'.1 (up bp)
  have ap : 0 < a := by
    apply Int.lt_of_not_ge; intro ha
    have t := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt bp)
    rw [Int.zero_mul] at t; omega
  have := Int.mul_pos ap (show 0 < y by omega)
  have := Int.mul_pos (show 0 < x by omega) bp
  have da := i.fmt.grid s.n s.pt (by rw [s.tg]; omega)
  have low := i.low
  have au : a ≤ G-T := by
    by_cases t : a = G
    · have bj := bounds (j-a*y-q)
      have := Int.mul_le_mul_of_nonneg_left yl (Int.le_of_lt s.pg.pos)
      rw [Int.mul_add,Int.mul_left_comm G 2] at this
      rw [t] at f jb bj; omega
    have := Int.le_of_dvd (show 0 < G-a by omega) (Int.dvd_sub (base s.dg) da)
    omega
  exact ⟨by omega,by omega,au,by omega,fun h => by have := fix h; omega,cost,f.2,
    da,by omega,by omega⟩
#print axioms signs
end Product
