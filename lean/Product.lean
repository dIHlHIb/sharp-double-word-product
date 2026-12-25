import Evaluation
open Binary
namespace Product
/-- DWTimesDW2, equation (1). Input ticks have size 1/R. All arithmetic
from the first product onwards counts ticks of size 1/R². -/
def run (N x a y b : Int) : Int × Int :=
  let h := rn N (x*y)
  let e := rn N (x*y-h)
  let q := rn N (x*b)
  let j := rn N (a*y+q)
  let w := rn N (e+j)
  fast N h w

def err (N x a y b : Int) :=
  let z := run N x a y b
  mag (z.1+z.2-(x+a)*(y+b))

def Valid (N x a : Int) := Word N x ∧ Word N a ∧ rn N (x+a) = x

def trial (p : Nat) : Bool :=
  let N := radix p
  let R := N*N
  let x := if p=3 then 96 else R+2*N
  let a := if p=3 then 7 else N-3
  let b := N-1
  let z := run N x a x b
  let P := (x+a)*(x+b)
  let E := err N x a x b
  rn N x == x && rn N a == a && rn N b == b &&
    rn N (x+a) == x && rn N (x+b) == x &&
    if p=3 then z == (10240,0) && E*N*N*10609 == P*23616
    else z == ((R+6*N)*R,0) && E == 5*R-12*N+3 && err N x b x a < E
#eval (trial 3,trial 4,trial 53)
set_option maxRecDepth 4096 in
theorem trials : trial 3 = true ∧ trial 4 = true ∧ trial 53 = true := by
  simp -zeta only [trial,err,run,fast,rn,checkStep]
  decide +kernel

theorem atThree :
    Valid 8 96 7 ∧ run 8 96 7 96 7 = (10240,0) ∧
    err 8 96 7 96 7 * 64 * 10609 = 103*103*23616 := by
  have n : Prec 8 := ⟨by decide, by decide⟩
  have f : rn 8 96 = 96 ∧ rn 8 7 = 7 ∧ rn 8 (96+7) = 96 ∧
      run 8 96 7 96 7 = (10240,0) ∧ err 8 96 7 96 7 * 64 * 10609 = 103*103*23616 := by
    simp -zeta only [err,run,fast,rn,checkStep]
    decide +kernel
  exact ⟨⟨f.1 ▸ rounded n 96, f.2.1 ▸ rounded n 7,f.2.2.1⟩,f.2.2.2⟩

theorem validAt {N : Int} (n : Prec N) (p : Binary.Pow N) (h : 16 ≤ N)
    {a : Int} (l : N-3 ≤ a) (r : a ≤ N-1) : Valid N (N*N+2*N) a := by
  have i := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt n.pos)
  have j := Int.dvd_add (factor (c:=N) n.even) (Int.dvd_refl (2*N))
  exact ⟨⟨_,p.twice,j,by rw [Int.mul_left_comm N 2 N]; unfold mag; omega⟩,
    ⟨1,Pow.one,Int.one_dvd _,by unfold mag; omega⟩,
    bin n p.twice (scale_mul 2 (show N*N=N*N from rfl))
      (by omega) (by omega) j (.inl (by omega))⟩
#print axioms trials
#print axioms atThree
end Product
