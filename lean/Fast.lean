import Binary

namespace Binary
variable {N x y z d : Int}
theorem Word.neg (w : Word N x) : Word N (-x) := by
  obtain ⟨d,p,u,b⟩ := w
  exact ⟨d,p,Int.dvd_neg.mpr u,by unfold mag at *; omega⟩
theorem Word.twice (w : Word N x) : Word N (2*x) := by
  obtain ⟨d,p,⟨k,rfl⟩,b⟩ := w
  refine ⟨_,p.twice,⟨k,by rw [Int.mul_assoc]⟩, ?_⟩
  rw [Int.mul_left_comm N 2 d]
  unfold mag at *; omega

theorem cutoff (n : Prec N) (x : Int) (w : Word N y) :
    ∃ b, step N (mag x) ∣ b ∧
      ((x ≤ b ∧ b ≤ y) ∨ (y ≤ b ∧ b ≤ x)) := by
  obtain ⟨p,h,g,_⟩ := spec n x
  let d := step N (mag x)
  by_cases e : d ∣ y
  · exact ⟨y,e,by omega⟩
  have a : N*d > 2*mag y := by
    apply Classical.byContradiction; intro z
    exact e (w.grid n p (by omega))
  have f : N*d ≤ 2*mag x := g.resolve_left (by
    intro l; apply e; change d = 1 at l; rw [l]; exact Int.one_dvd _)
  obtain ⟨k,hk⟩ := n.even
  have r : N*d = 2*(k*d) := by rw [hk,Int.mul_assoc]
  have i := bounds x
  have j := bounds y
  by_cases u : x ≥ 0
  · exact ⟨k*d,times ..,by omega⟩
  · exact ⟨-(k*d),Int.dvd_neg.mpr (times ..),by omega⟩

theorem rn_le (n : Prec N) (w : Word N y) (h : x ≤ y) : rn N x ≤ y := by
  obtain ⟨b,u,v⟩ := cutoff n x w
  have := quant_le (spec n x).2.2.2 u (by omega)
  omega
theorem le_rn (n : Prec N) (w : Word N y) (h : y ≤ x) : y ≤ rn N x := by
  obtain ⟨b,u,v⟩ := cutoff n x w
  have := quant_ge (spec n x).2.2.2 u (by omega)
  omega
theorem nearest (n : Prec N) (w : Word N y) (x : Int) :
    mag (x-rn N x) ≤ mag (x-y) := by
  obtain ⟨b,u,v⟩ := cutoff n x w
  obtain ⟨g,k⟩ := (spec n x).2.2.2
  have l := bounds (x-y)
  have j := bounds (x-rn N x)
  by_cases f : mag (x-rn N x) ≤ mag (x-y)
  · exact f
  have := small (Int.dvd_sub u g) (by omega) (by omega)
  omega

theorem Word.zero (n : Prec N) : Word N 0 := by
  have w := rounded n 0
  rw [rn_zero n] at w; exact w

theorem mag_rn (n : Prec N) (x : Int) : mag (rn N x) = rn N (mag x) := by
  have a := bounds (rn N x)
  have b := bounds x
  by_cases k : 0 ≤ x
  · rw [show mag x = x by omega]; have := le_rn n (Word.zero n) k; omega
  · rw [show mag x = -x by omega,rn_neg n]
    have := rn_le n (Word.zero n) (show x ≤ 0 by omega); omega

theorem Word.join (u : Word N x) (v : Word N y) (n : Prec N)
    (h : mag z ≤ mag x) (k : mag z ≤ mag y)
    (g : ∀ t : Int, Pow t → t ∣ x → t ∣ y → t ∣ z) : Word N z := by
  obtain ⟨p,a,b,_⟩ := spec n z
  refine ⟨_,p,g _ p ?_ ?_,Int.le_of_lt a⟩
  · cases b with
    | inl e => rw [e]; exact Int.one_dvd _
    | inr e => exact u.grid n p (by omega)
  · cases b with
    | inl e => rw [e]; exact Int.one_dvd _
    | inr e => exact v.grid n p (by omega)

theorem residual (n : Prec N) (u : Word N x) (v : Word N y) :
    Word N (x+y-rn N (x+y)) := by
  apply u.join v n
  · have := nearest n v (x+y); rw [show x+y-y = x by omega] at this; exact this
  · have := nearest n u (x+y); rw [show x+y-x = y by omega] at this; exact this
  · intro t p a b
    have w := Int.dvd_add a b
    -- Only the power-of-two part is needed. 
    exact Int.dvd_sub w (round_grid n (by assumption) w)

def fast (N x y : Int) : Int × Int :=
  let h := rn N (x+y)
  (h, rn N (y-rn N (h-x)))

theorem fast_pos (n : Prec N) (u : Word N x) (v : Word N y) (h : mag y ≤ x) :
    (fast N x y).1 + (fast N x y).2 = x+y := by
  let z := rn N (x+y)
  have l := bounds y
  have a : 0 ≤ z := le_rn n (Word.zero n) (by omega : 0 ≤ x+y)
  have b : z ≤ 2*x := rn_le n u.twice (by omega : x+y ≤ 2*x)
  have t : Word N (z-x) := by
    by_cases k : 2*z ≥ x
    · exact (rounded n (x+y)).join u n
        (by change mag (z-x) ≤ mag z; unfold mag; omega)
        (by unfold mag; omega) (fun _ _ c d => Int.dvd_sub c d)
    have r : 2*(x+y) ≤ x := by
      by_cases e : mag x ≤ N
      · have f : Word N (x+y) := ⟨1,Pow.one,Int.one_dvd _,by
          have q := nearest n u (x+y)
          change mag (x+y-z) ≤ _ at q
          have j := bounds (x+y-z)
          rw [show x+y-x=y by omega] at q
          by_cases s : x+y ≥ x
          · have := le_rn n u s; change x ≤ z at this; omega
          unfold mag at *; omega⟩
        have : z = x+y := f.fix n
        omega
      have g := u.grid n Pow.one.twice (by omega)
      rw [Int.mul_one] at g
      obtain ⟨m,rfl⟩ := g
      have w : Word N m := by
        obtain ⟨d,p,i,j⟩ := u
        cases p.cases Pow.one with
        | inl f => have := Int.le_of_dvd (by decide : (0:Int)<1) f
                   have := p.pos
                   rw [show d = 1 by omega,Int.mul_one] at j; omega
        | inr f =>
          obtain ⟨_,_⟩ := f
          obtain ⟨k,eq⟩ := p
          cases k with
          | zero => change d = 1 at eq; rw [eq,Int.mul_one] at j; omega
          | succ k =>
            let c : Int := ↑(2^k:Nat)
            have de : d = 2*c := by rw [eq,Nat.pow_succ,Int.natCast_mul]; unfold c; omega
            rw [de,Int.mul_left_comm] at j
            obtain ⟨w,rw⟩ := i
            rw [de,Int.mul_assoc] at rw
            exact ⟨c,⟨k,rfl⟩,⟨w,by omega⟩,by unfold mag at *; omega⟩
      by_cases j : m ≤ 2*m+y
      · have : m ≤ z := le_rn n w j; omega
      omega
    have f := u.join v n (z:=x+y) (by unfold mag; omega) (by unfold mag; omega)
        (fun _ _ c d => Int.dvd_add c d)
    rw [show z-x = y by have : z = x+y := f.fix n; omega]
    exact v
  change z+rn N (y-rn N (z-x)) = x+y
  rw [t.fix n,show y-(z-x) = x+y-z by omega]
  have j : Word N (x+y-z) := residual n u v
  rw [j.fix n]
  omega

theorem fast_neg (n : Prec N) (x y : Int) :
    fast N (-x) (-y) = (-(fast N x y).1, -(fast N x y).2) := by
  unfold fast
  dsimp only
  rw [show -x + -y = -(x+y) by omega, rn_neg n,
      show -rn N (x+y) - -x = -(rn N (x+y)-x) by omega, rn_neg n,
      show -y - -rn N (rn N (x+y)-x) = -(y-rn N (rn N (x+y)-x)) by omega,rn_neg n]
theorem fast_sum (n : Prec N) (u : Word N x) (v : Word N y) (h : mag y ≤ mag x) :
    (fast N x y).1 + (fast N x y).2 = x+y := by
  have := bounds x
  by_cases a : x ≥ 0
  · exact fast_pos n u v (by omega)
  · have k := fast_pos n u.neg v.neg (by unfold mag at *; omega)
    rw [fast_neg n] at k
    dsimp only at k; omega

#print axioms fast_sum
end Binary
