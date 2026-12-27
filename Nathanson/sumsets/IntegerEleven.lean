import IntegerJoin
import IntegerInteraction

/-!
# All spectra of an eleven-letter core

The implication {4,5} ⇒ 2 or 3 is its only mixed obstruction.
The remaining local condition 7 ⇒ 6 is independent.
-/
set_option autoImplicit false
namespace AbelianSpectra.Masks.Interaction
open Scalar Nathanson
universe v
variable {Q : Type v} {T : Q → Set Int} {X : Set Nat}

def condition (X : Set Nat) :=
  (4∈X → 5∈X → 2∈X ∨ 3∈X) ∧ (7∈X → 6∈X)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem onset : Cutoff C 0 8 := by
  refine refine_cut (by decide) (B:=120)
    (list_cutoff (d:=129) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (by decide) ?_
  unfold Check Includes
  decide +kernel

theorem need (r : (⋂ q,T q)=C) (s : SumSpectrum T=X) : condition X :=
  ⟨interaction r s,descend (by decide) (by unfold Check Includes; decide +kernel)
    r s (by decide)⟩

def recipe (a b c d e f : Bool) :=
  entry a 2 123 ++ entry b 3 (if a && c then 142 else 238) ++
  entry c 4 157 ++ entry (a && b && c) 4 190 ++
  entry d 5 (if a && b && !c then 361 else 148) ++
  entry e 6 664 ++ entry f 7 793

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem works : ∀ a b c d e f : Bool,
    (a=true → b=true → c=true ∨ d=true) → (e=true → f=true) →
    verify letters (recipe a b c d e f) := by decide +kernel

theorem give (p : condition X) : Covers letters 8 X := by
  classical
  have u : 2∉X → 3∉X → 4∉X ∨ 5∉X := by
    unfold condition at p
    tauto
  have v : 6∉X → 7∉X := mt p.2
  refine ⟨recipe (decide (2∉X)) (decide (3∉X)) (decide (4∉X))
    (decide (5∉X)) (decide (6∉X)) (decide (7∉X)),
    works _ _ _ _ _ _ (by simpa only [decide_eq_true_eq] using u)
      (by simpa only [decide_eq_true_eq] using v),?_⟩
  intro i g l
  simp only [recipe,List.map_append,List.mem_append,projection_entry,decide_eq_true_eq,
    Bool.and_eq_true]
  have h : i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem classification (Q : Type v) [Infinite Q] (X : Set Nat) :
    (X∈SumH Q C ↔ Basic X 8 ∧ condition X) ∧
    (X∈SumHstar C ↔ Basic X 8 ∧ condition X) :=
  rule Q (by decide) onset X _ (fun _ => need) (fun _ => give)

#print axioms onset
#print axioms need
#print axioms works
#print axioms classification
end AbelianSpectra.Masks.Interaction
