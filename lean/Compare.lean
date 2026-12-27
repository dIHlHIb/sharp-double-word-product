import Uniform
namespace Product
open Binary
variable {N T G R O A B : Int}

def targetE (G T : Int) := 5*(G*G)-12*(G*T)+3*(T*T)
def targetP (R G T : Int) := (R+3*G-3*T)*(R+3*G-T)

structure Prices (R G T A B : Int) : Prop where
  pos : 0 < A
  den : 0 < B
  cheap : 2*(A*R) < B*G
  first : 4*(B*(G*G)) < A*((R-G)*(R-G))
  second : 9*(B*(G*G)) < 2*(A*((R+G)*(R+G)))
  third : 5*(B*(G*G)) < A*(R*R+9*(R*G))
  fourth : 39*(B*(G*G)) < 8*(A*(R*R+8*(R*G)))
  last : B*(5*(G*G)-4*(G*T)+T*T) < A*(R*R+8*(R*G)-2*(G*G))

theorem bigScale (s : Scale N T G R O) (h : 64 ≤ N) :
    0 < T ∧ 64*T ≤ G ∧ 64*G ≤ R := by
  have i := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt s.pt.pos)
  have j := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt s.pg.pos)
  rw [s.tg] at i; rw [s.gu] at j
  exact ⟨s.pt.pos,i,j⟩

set_option maxHeartbeats 1000000 in
theorem prices (s : Scale N T G R O) (h : 64 ≤ N) :
    Prices R G T (targetE G T) (targetP R G T) := by
  have z := bigScale s h
  have rt : R*T=G*G := by rw [←s.gu,Int.mul_right_comm,s.tg]
  have tp := s.pt.pos
  have gp := s.pg.pos
  have rp := s.pu.pos
  have gt := Int.mul_le_mul_of_nonneg_left z.2.1 (Int.le_of_lt gp)
  rw [Int.mul_left_comm] at gt
  have tt := Int.mul_pos tp tp
  have gg := Int.mul_pos gp gp
  have a : 0 < targetE G T := by unfold targetE; omega
  have b : targetP R G T = R*R+6*(R*G)+targetE G T := by
    unfold targetP targetE
    simp only [Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,
      Int.mul_left_comm R 3,Int.mul_left_comm G 3,Int.mul_left_comm T 3,
      Int.mul_comm T R,Int.mul_comm G R,Int.mul_comm T G,rt]
    omega
  rw [b]
  have rg := Int.mul_pos rp gp
  have rr := Int.mul_pos rp rp
  have d : 0 < R*R+6*(R*G)+targetE G T := by omega
  have e := Int.mul_le_mul_of_nonneg_left z.2.2 (Int.le_of_lt rp)
  rw [Int.mul_left_comm] at e
  have f := Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt gp)
  rw [Int.mul_left_comm] at f
  have cheap : 2*(targetE G T*R) < (R*R+6*(R*G)+targetE G T)*G := by
    have ta := Int.mul_le_mul_of_nonneg_left z.2.1 (Int.le_of_lt tp)
    rw [Int.mul_left_comm,Int.mul_comm T G] at ta
    have k := Int.mul_le_mul_of_nonneg_right (show targetE G T ≤ 5*(G*G) by
      unfold targetE; omega) (Int.le_of_lt rp)
    have i := Int.mul_pos a gp
    rw [Int.mul_assoc,Int.mul_assoc G,Int.mul_comm G R] at k
    rw [Int.add_mul,Int.add_mul,Int.mul_assoc 6,Int.mul_comm (R*R) G,Int.mul_comm (R*G) G]
    have := Int.mul_pos gp rg
    omega
  have m (x : Int) (hx : 0 ≤ x) : 64*(x*T) ≤ x*G ∧ 64*(x*G) ≤ x*R := by
    rw [←Int.mul_left_comm,Int.mul_left_comm 64 x G]
    exact ⟨Int.mul_le_mul_of_nonneg_left z.2.1 hx,Int.mul_le_mul_of_nonneg_left z.2.2 hx⟩
  have h₁ := (m (R*(G*G)) (Int.le_of_lt (Int.mul_pos rp gg))).2
  have h₂ := (m (G*(G*G)) (Int.le_of_lt (Int.mul_pos gp gg))).2
  have h₃ := (m (G*(G*G)) (Int.le_of_lt (Int.mul_pos gp gg))).1
  have h₄ := (m (G*(G*T)) (Int.le_of_lt (Int.mul_pos gp (Int.mul_pos gp tp)))).1
  have h₅ := (m (G*(T*T)) (Int.le_of_lt (Int.mul_pos gp tt))).1
  have h₆ := (m (T*(T*T)) (Int.le_of_lt (Int.mul_pos tp tt))).1
  have h₇ := Int.mul_pos tt tt
  refine ⟨a,d,cheap,?_,?_,?_,?_,?_⟩ <;>
    simp only [targetE,Int.add_mul,Int.sub_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,
      Int.mul_left_comm R 5,Int.mul_left_comm R 4,Int.mul_left_comm R 3,
      Int.mul_left_comm G 5,Int.mul_left_comm G 4,Int.mul_left_comm G 3,
      Int.mul_left_comm T 5,Int.mul_left_comm T 4,Int.mul_left_comm T 3,
      Int.mul_left_comm R 9,Int.mul_left_comm G 9,Int.mul_left_comm T 9,
      Int.mul_left_comm R 8,Int.mul_left_comm G 8,Int.mul_left_comm T 8,
      Int.mul_left_comm R 2,Int.mul_left_comm G 2,Int.mul_left_comm T 2,
      Int.mul_left_comm G R,Int.mul_left_comm T G,Int.mul_left_comm T R,
      Int.mul_comm T R,Int.mul_comm G R,Int.mul_comm T G,
      show R*(G*T) = G*(G*G) by rw [Int.mul_left_comm,rt],
      show R*(T*T) = G*(G*T) by rw [←Int.mul_assoc,rt,Int.mul_assoc],
      show R*(G*(G*T)) = G*(G*(G*G)) by rw [Int.mul_left_comm,Int.mul_left_comm R G,rt],
      show R*(G*(T*T)) = G*(G*(G*T)) by rw [Int.mul_left_comm,←Int.mul_assoc R,rt,Int.mul_assoc],
      rt] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ ⊢ <;> omega
#print axioms prices
end Product
