import IntegerLaw

/-!
# A six-letter integer core with a genuine two-premise implication
-/
set_option autoImplicit false
namespace AbelianSpectra.Masks
open Scalar Nathanson
universe v
variable {Q : Type v} {T : Q → Set Int} {X : Set Nat}

def entry (b : Bool) (h x : Nat) := if b then [(h,x)] else []

theorem projection_entry (b : Bool) (i h x : Nat) :
    i∈(entry b h x).map Prod.fst ↔ b ∧ i=h := by
  cases b <;> simp [entry]

namespace Join
def letters := [0,5,8,17,18,21]
def C := Core letters
def condition (X : Set Nat) := 3∈X → 4∈X → 2∈X

theorem onset : Cutoff C 0 5 := by
  refine refine_cut (by decide) (B:=17)
    (list_cutoff (d:=21) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by decide) ?_
  unfold Check Includes
  decide +kernel

theorem need (r : (⋂ q,T q)=C) (s : SumSpectrum T=X) : condition X := by
  intro h k
  by_contra b
  have u : Includes (options letters 2 1) (sums letters 2 ||| 2^33) := by
    unfold Includes
    decide +kernel
  have v := force (by decide) r s (by decide) b h u
  exact impossible r s v v k (by decide +kernel)

def recipe (a b c : Bool) :=
  entry a 2 (if b then 15 else 33) ++ entry b 3 20 ++
  entry (a && b) 3 32 ++ entry c 4 66

theorem works : ∀ a b c : Bool, (a=true → b=true ∨ c=true) →
    verify letters (recipe a b c) := by decide +kernel

theorem give (p : condition X) : Covers letters 5 X := by
  classical
  have u : 2∉X → 3∉X ∨ 4∉X := by
    unfold condition at p
    tauto
  refine ⟨recipe (decide (2∉X)) (decide (3∉X)) (decide (4∉X)),
    works _ _ _ (by simpa only [decide_eq_true_eq] using u),?_⟩
  intro i g v
  simp only [recipe,List.map_append,List.mem_append,projection_entry,decide_eq_true_eq,
    Bool.and_eq_true]
  have h : i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases h with rfl|rfl|rfl|rfl <;> simp

theorem classification (Q : Type v) [Infinite Q] (X : Set Nat) :
    (X∈SumH Q C ↔ Basic X 5 ∧ condition X) ∧
    (X∈SumHstar C ↔ Basic X 5 ∧ condition X) :=
  rule Q (by decide) onset X _ (fun _ => need) (fun _ => give)

#print axioms onset
#print axioms need
#print axioms works
#print axioms classification
end Join
end AbelianSpectra.Masks
