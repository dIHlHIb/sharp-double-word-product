import Product
namespace Product
open Binary
variable {N G U O : Int}

theorem trace (c : Scale N N G U O) (h : 16 ≤ N) :
    let x := G+2*N
    let a := N-3
    let b := N-1
    run N x a x b = (O+6*U,0) ∧ err N x a x b = 5*G-12*N+3 ∧
    err N x b x a < err N x a x b := by
  dsimp only
  have sz := c.large h
  have gg : G*G = O := by rw [←c.uo,←c.gu,←Int.mul_assoc,c.tg]
  have gn : G*N = U := by rw [Int.mul_comm,c.gu]
  have xy : (G+2*N)*(G+2*N) = O+4*U+4*G := by
    simp only [Int.add_mul,Int.mul_add,Int.mul_assoc,Int.mul_left_comm G (2:Int),
      Int.mul_left_comm N (2:Int),gn,gg,c.tg,c.gu]; omega
  have xb : (G+2*N)*(N-1) = U+G-2*N := by
    simp only [Int.add_mul,Int.mul_sub,Int.mul_assoc,Int.mul_one,gn,c.tg]; omega
  have ay : (N-3)*(G+2*N) = U-G-6*N := by
    simp only [Int.sub_mul,Int.mul_add,Int.mul_left_comm N (2:Int),c.gu,c.tg]; omega
  have P : (G+2*N+(N-3))*(G+2*N+(N-1)) = O+6*U+5*G-12*N+3 := by
    rw [Int.add_mul,Int.mul_add (G+2*N),Int.mul_add (N-3),xy,xb,ay]
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_one,Int.mul_one,c.tg]; omega
  have d2 := dc (by decide : (2:Int) ∣ 8) c.do'
  have g2 := dc (by decide : (2:Int) ∣ 8) c.du
  have g4 := dc (by decide : (4:Int) ∣ 8) c.du
  have hh := bin c.n c.pu.twice (scale_mul 2 c.uo) (x:=O+4*U+4*G)
    (by omega) (by omega) (Int.dvd_add d2 (mult (by decide : (2:Int) ∣ 4) U)) (.inl (by omega))
  have e0 : Word N (4*G) := ⟨G,c.pg,times ..,by rw [c.gu]; unfold mag; omega⟩
  have q := bin c.n c.pg.twice (scale_mul 2 c.gu) (x:=U+G-2*N) (by omega) (by omega)
    g2 (.inl (by omega))
  have j := bin c.n c.pg.twice (scale_mul 2 c.gu) (x:=U-G-6*N+U)
    (by omega) (by omega) (Int.dvd_sub (dm g2 2) (Int.dvd_refl (2*G))) (.inl (by omega))
  have w := bin c.n (p4 c.pg) (scale_mul 4 c.gu) (x:=4*G+(2*U-2*G))
    (by omega) (by omega) (dm g4 2) (.inr ⟨by omega,by omega, by
      rw [show 2*(4*G)=8*G by omega]; exact dm c.du 2⟩)
  have hz : Word N (O+6*U) := ⟨_,c.pu.twice,Int.dvd_add d2 (mult (by decide : (2:Int) ∣ 6) U),
    by rw [scale_mul 2 c.uo]; unfold mag; omega⟩
  have hw : Word N (2*U) := ⟨_,c.pg.twice,dm g2 2,by rw [scale_mul 2 c.gu]; unfold mag; omega⟩
  have out : run N (G+2*N) (N-3) (G+2*N) (N-1) = (O+6*U,0) := by
    unfold run fast
    dsimp only
    rw [xy,hh,show O+4*U+4*G-(O+4*U)=4*G by omega,e0.fix c.n,xb,q,ay,j,w,
      show O+4*U+2*U=O+6*U by omega,hz.fix c.n,show O+6*U-(O+4*U)=2*U by omega,
      hw.fix c.n,Int.sub_self,rn_zero c.n]
  have E : err N (G+2*N) (N-3) (G+2*N) (N-1) = 5*G-12*N+3 := by
    unfold err; rw [out,P]; dsimp only; unfold mag; omega
  refine ⟨out,E,?_⟩
  have q' := bin c.n c.pg c.gu (x:=U-G-6*N)
    (by omega) (by omega) (Int.dvd_sub (base c.du) (Int.dvd_refl G)) (.inl (by omega))
  have j' := bin c.n c.pg.twice (scale_mul 2 c.gu) (x:=U+G-2*N+(U-G))
    (by omega) (by omega) (dm g2 2) (.inl (by omega))
  have hw' : Word N (4*G+2*U) := ⟨_,p4 c.pg,Int.dvd_add (Int.dvd_refl _) (dm g4 2),
    by rw [scale_mul 4 c.gu]; unfold mag; omega⟩
  have high := rounded c.n (O+4*U+4*G)
  rw [hh] at high
  have fast' := fast_sum c.n high hw' (by unfold mag; omega)
  rw [E]
  unfold err run
  dsimp only
  rw [xy,hh,show O+4*U+4*G-(O+4*U)=4*G by omega,e0.fix c.n,
      Int.mul_comm (G+2*N) (N-3),ay,q',Int.mul_comm (N-1) (G+2*N),xb,j',
      hw'.fix c.n,fast',Int.mul_comm (G+2*N+(N-1)),P]
  unfold mag; omega

theorem witness (p : Nat) (hp : 4 ≤ p) :
    let N := radix p
    let R := N*N
    let x := R+2*N
    let a := N-3
    let b := N-1
    Valid N x a ∧ Valid N x b ∧ run N x a x b = ((R+6*N)*R,0) ∧
    err N x a x b = 5*R-12*N+3 ∧ err N x b x a < err N x a x b := by
  have c := scales p p (by omega)
  have h : 16 ≤ radix p := radix_ge (k:=4) hp
  have i := trace c h
  dsimp only at i ⊢
  refine ⟨validAt c.n (pow_radix p) h (by omega) (by omega),
    validAt c.n (pow_radix p) h (by omega) (by omega),?_,i.2⟩
  rw [i.1,Int.add_mul,Int.mul_assoc,Int.mul_assoc]

#print axioms witness
end Product
