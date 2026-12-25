import Scale
open Binary
namespace Binary
/-- A candidate for the exponent. Its search range only affects whether
kernel evaluation is fast. A failed check falls back to the specification. -/
def guess (N t : Int) : Nat → Nat → Nat
  | 0, k => k
  | l+1, k =>
    let u := k+2^l
    guess N t l (if N*radix u ≤ t then u else k)

def checked (N t : Int) :=
  let d := radix (guess N t 9 0 + 1)
  if t < N then 1 else
  if 0 < N ∧ N*d ≤ 2*t ∧ t < N*d then d else step N t

theorem checkStep (N t : Int) : step N t = checked N t := by
  unfold checked
  dsimp only
  split
  · rename_i h; unfold step; rw [if_pos h]
  · split
    · rename_i s l
      let d := radix (guess N t 9 0+1)
      have p : Pow d := pow_radix _
      have dp := p.pos
      obtain ⟨n,a,b⟩ := l
      have j := spacing n (show 0 ≤ t by omega)
      obtain ⟨q,u,v⟩ := j
      have r : step N t ≠ 1 := by intro w; rw [w,Int.mul_one] at u; omega
      have h := v.resolve_left r
      have t1 := q.pos
      change step N t = d
      change N*d ≤ _ at a
      change t < N*d at b
      apply Int.dvd_antisymm (by omega) (by omega)
      · cases q.cases p with
        | inl g => exact g
        | inr g =>
          have := Int.mul_le_mul_of_nonneg_left (Int.le_of_dvd t1 g) (Int.le_of_lt n)
          rw [Int.mul_left_comm] at this; omega
      · cases p.cases q with
        | inl g => exact g
        | inr g =>
          have := Int.mul_le_mul_of_nonneg_left (Int.le_of_dvd dp g) (Int.le_of_lt n)
          rw [Int.mul_left_comm] at this; omega
    · rfl
end Binary
