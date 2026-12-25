import Attainment
namespace Product
open Binary
/-- For the ordered witness, 0 < 5 − C_p < 44/N. -/
theorem difference (N : Int) (h : 16 ≤ N) :
    let R := N*N
    let P := (R+2*N+(N-3))*(R+2*N+(N-1))
    let E := 5*R-12*N+3
    0 < P ∧ 0 < 5*P-E*R ∧ (5*P-E*R)*N < 44*P := by
  dsimp only
  have g : 0 < N := by omega
  have p := Int.mul_pos g g
  have q := Int.mul_pos g p
  have f := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt g)
  have j := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt p)
  have k := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt q)
  have l := Int.mul_pos g q
  have m : (N*N+2*N+(N-3))*(N*N+2*N+(N-1)) =
      N*(N*(N*N))+6*(N*(N*N))+5*(N*N)-12*N+3 := by
    simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,
      Int.mul_one,Int.one_mul,Int.mul_left_comm N (2:Int), Int.mul_left_comm N (3:Int)]
    omega
  rw [m]
  have a : 5*(N*(N*(N*N))+6*(N*(N*N))+5*(N*N)-12*N+3) -
      (5*(N*N)-12*N+3)*(N*N) = 42*(N*(N*N))+22*(N*N)-60*N+15 := by
    simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc]
    omega
  rw [a]
  simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc]
  omega

/-- Any smaller rational coefficient fails, even on the positive examples. -/
theorem lower (A B : Int) (pos : 0 < B) (lt : A < 5*B) :
    ∃ p : Nat, 4 ≤ p ∧
      let N := radix p
      let R := N*N
      ∃ x a y b : Int, R ≤ x ∧ x < 2*R ∧ R ≤ y ∧ y < 2*R ∧
        Valid N x a ∧ Valid N y b ∧
        A*((x+a)*(y+b)) < B*(err N x a y b * R) := by
  let p := (44*B+4).toNat
  have hp : 4 ≤ p := by unfold p; omega
  let N := radix p
  have n : 44*B < N := by
    have t := Nat.lt_two_pow_self (n:=p)
    unfold N radix p at *; omega
  have h : 16 ≤ N := by omega
  have w := witness p hp
  let R := N*N
  let x := R+2*N
  let P := (x+(N-3))*(x+(N-1))
  let E := 5*R-12*N+3
  have hi : x < 2*R := by
    have := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ N by omega)
    unfold x R; omega
  have l : R ≤ x := by unfold x; omega
  refine ⟨p,hp,x,N-3,x,N-1,l,hi,l,hi,w.1,w.2.1,?_⟩
  change A*P < B*(err N x (N-3) x (N-1) * R)
  have eq : err N x (N-3) x (N-1) = E := w.2.2.2.1
  rw [eq]
  have d : 0 < P ∧ 0 < 5*P-E*R ∧ (5*P-E*R)*N < 44*P := difference N h
  have i := Int.mul_lt_mul_of_pos_left n d.2.1
  rw [Int.mul_left_comm _ 44,Int.mul_comm _ B] at i
  have j := Int.mul_le_mul_of_nonneg_right (show A+1 ≤ 5*B by omega) (Int.le_of_lt d.1)
  rw [Int.add_mul,Int.one_mul,Int.mul_assoc] at j
  rw [Int.mul_sub,Int.mul_left_comm B 5] at i
  omega
#print axioms difference
#print axioms lower
end Product
