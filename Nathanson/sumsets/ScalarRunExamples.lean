import ScalarDecide
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Running the finite decision procedures

The examples below compare the three algorithms in the order indexed,
decreasing, free. The modular computation is made on a finite model.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar.Run.Examples

def test (G : Type) [AddCommGroup G] [DecidableEq G]
    (C E : Finset G) (e n : Nat) (Y : Finset Nat) :=
  (index C E e n Y, chain C E e n Y, free C n Y)

def small : Finset Int := {0,1,4,5}
def wide : Finset Int := {0,5,8,17,18,21}
#eval test Int small {0} 0 3 {1,3}
#eval test Int wide {0} 0 4 {1,3}
#eval test Int wide {0} 0 4 {1,4}
#eval test Int wide {0} 0 4 {1,3,4}

abbrev K := ZMod 20 × ZMod 2
def core : Finset K := {(0,0),(1,0),(19,0),(7,1),(9,1),(18,1)}
def doubles : Finset K := (Finset.univ : Finset K).image (fun x => 2 • x)
theorem doubles_eq : (doubles:Set K)=multiples K 2 := by
  ext x
  simp [doubles,multiples]

#eval test K core doubles 2 5 {1,3}
#eval test K core doubles 2 5 {1,3,4}
#eval test K core doubles 2 5 {1,2,3,4,5}

-- Numbers of admissible prefixes in the three tests.
#eval ((catalogue 5 (index core doubles 2 5)).card,
       (catalogue 5 (chain core doubles 2 5)).card,
       (catalogue 5 (free core 5)).card)

set_option maxHeartbeats 2000000 in
theorem small_computation : free small 3 {1,3}=true := by decide +kernel

/-- A spectrum of integers obtained by kernel reduction of the general
algorithm, with the given infinite index type and also by a decreasing chain. -/
theorem small_exact (Q : Type*) [Infinite Q] :
    ({1,3}:Set Nat)∈Nathanson.SumH Q (small:Set Int) ∧
    ({1,3}:Set Nat)∈Nathanson.SumHstar (small:Set Int) := by
  have s : 0∈small := by decide
  have l : (↑({1,3}:Finset Nat):Set Nat)⊆upto 3 := by
    intro x u
    have v : x=1 ∨ x=3 := by simpa using u
    change x≤3
    omega
  have t := fixed_torsionFree Q s l
  simpa using And.intro (t.1.mp small_computation) (t.2.mp small_computation)

#print axioms small_computation
#print axioms small_exact
end AbelianSpectra.Scalar.Run.Examples
