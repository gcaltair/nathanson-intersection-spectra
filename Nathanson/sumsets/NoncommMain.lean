import NoncommGroup
import NoncommExact
import OriginalFormulation
import Mathlib.GroupTheory.Finiteness

/-!
Nathanson's two product-intersection questions on a fixed noncommutative
group with a fixed finite symmetric generating set. In the construction
every failed order has exactly one additional persistent product. Both
the group and the exceptional products are independent of the spectrum.
-/
set_option autoImplicit false
namespace UniversalCore.Light
open Nathanson
universe v

theorem gen_closure : Subgroup.closure generators = ⊤ := by
  apply top_unique
  intro x hx; clear hx
  obtain ⟨_,L,rfl,p,rfl⟩ := gen_all x
  induction L with
  | nil => exact (Subgroup.closure generators).one_mem
  | cons a L ih =>
    rw [List.prod_cons]
    exact (Subgroup.closure generators).mul_mem
      (Subgroup.subset_closure (p _ (by simp))) (ih (fun _ t => p _ (List.mem_cons_of_mem _ t)))

theorem group_fg : Group.FG ExampleGroup :=
  Group.fg_iff.mpr ⟨generators,gen_closure,gen_finite⟩

/-- The output in the language of the two original questions. -/
theorem problem_six_fixed (X : Set Nat) :
    X ∈ Hstar generators ↔ 0 ∉ X ∧ 1 ∈ X :=
  six_iff.trans (gen_universal _)

theorem problem_two_fixed (Q : Type v) [Infinite Q] (X : Set Nat) :
    X ∈ H Q generators ↔ 0 ∉ X ∧ 1 ∈ X :=
  two_iff.trans (universal_indexed gen_universal gen_finite (infinite_iff.mpr inferInstance))

def family (X : Set Nat) : Nat → Set ExampleGroup :=
  Stage steps axes target (fun h => h ∈ X)

def exceptionAt (h : Nat) : ExampleGroup := stamp (target h) 0 0

theorem power_ball {C : Set ExampleGroup} {x : ExampleGroup} {h : Nat} (l : 0 < h) :
    x ∈ power C h ↔ x ∈ Ball C h :=
  (as_power C h x).trans (word_ball l)

theorem family_strict (X : Set Nat) (q : Nat) : family X (q+1) ⊂ family X q :=
  Set.ssubset_iff_exists.mpr ⟨fun _ p => decreasing steps axes target (fun h => h ∈ X)
    q (q+1) (Nat.le_succ _) _ p,strict steps target (fun h => h ∈ X) axes_small q⟩

theorem family_core (X : Set Nat) : (⋂ q, family X q) = generators :=
  Set.ext fun x => Set.mem_iInter.trans
    (stage_core steps_traps axes_fin axes_zero (fun h => h ∈ X) x).symm

theorem family_orders (X : Set Nat) (one : 1 ∈ X) (h : Nat) (l : 0 < h) :
    power generators h = (⋂ q, power (family X q) h) ↔ h ∈ X := by
  rw [Set.ext_iff,stage_orders steps_traps axes_fin axes_zero (X:=fun h => h ∈ X) one l]
  simp only [Set.mem_iInter,power_ball l]
  exact ⟨fun r x => (r x).symm,fun r x => (r x).symm⟩

theorem family_spectrum (X : Set Nat) (zero : 0 ∉ X) (one : 1 ∈ X) :
    Spectrum (family X) = X := by
  ext h
  change (0<h ∧ power (⋂ q, family X q) h = ⋂ q, power (family X q) h) ↔ h ∈ X
  rw [family_core]
  cases h with
  | zero => simp [zero]
  | succ n =>
    rw [family_orders X one _ (Nat.succ_pos _),and_iff_right (Nat.succ_pos _)]

theorem exception_gap (h : Nat) (l : 2 ≤ h) : exceptionAt h ∉ power generators h :=
  fun p => steps_traps.gap h l (project ((power_ball (by omega : 0<h)).mp p))

/-- Exact set difference at every absent positive order. -/
theorem unique_extra (X : Set Nat) (h : Nat) (l : 2 ≤ h) (bad : h ∉ X) :
    (⋂ q, power (family X q) h) \ power generators h = {exceptionAt h} := by
  ext x
  have hp : 0<h := by omega
  rw [Set.mem_sdiff,Set.mem_iInter,Set.mem_singleton_iff]
  have z : (∀ q, x ∈ power (family X q) h) ↔
      x ∈ power generators h ∨ 2 ≤ h ∧ h ∉ X ∧ x = exceptionAt h := by
    simp only [power_ball hp]
    exact exact_stage steps_traps axes_fin axes_zero (X:=fun h => h ∈ X)
  rw [z]
  constructor
  · rintro ⟨p,u⟩
    exact (p.resolve_left u).2.2
  · rintro rfl
    exact ⟨.inr ⟨l,bad,rfl⟩,exception_gap h l⟩

/-- Reindexing through a surjection preserves every intersection. -/
theorem indexed_exact (Q : Type v) [Infinite Q] (X : Set Nat) (zero : 0 ∉ X) (one : 1 ∈ X) :
    ∃ A : Q → Set ExampleGroup, (Set.range A).Infinite ∧ (⋂ q, A q) = generators ∧
      Spectrum A = X ∧ ∀ h, 2 ≤ h → h ∉ X →
        (⋂ q, power (A q) h) \ power generators h = {exceptionAt h} := by
  let f : Q → Nat := Function.invFun (Infinite.natEmbedding Q)
  have onto : Function.Surjective f := Function.invFun_surjective (Infinite.natEmbedding Q).injective
  let A := fun q => family X (f q)
  have c : (⋂ q, A q) = ⋂ n, family X n :=
    Set.iInter_congr_of_surjective f onto (fun _ => rfl)
  have p (h : Nat) : (⋂ q, power (A q) h) = ⋂ n, power (family X n) h :=
    Set.iInter_congr_of_surjective f onto (fun _ => rfl)
  have s : Spectrum A = Spectrum (family X) := by
    unfold Spectrum
    simp only [c,p]
  refine ⟨A,?_,c.trans (family_core X),s.trans (family_spectrum X zero one),?_⟩
  · have i : ProductIntersections.OriginalChain (fun n z => z ∈ family X n) := by
      apply ProductIntersections.original_chain.mpr
      exact ⟨decreasing _ _ _ _,fun n =>
        ⟨n,Nat.le_refl n,Set.exists_of_ssubset (family_strict X n)⟩⟩
    apply ((range_iff (family X)).mp i.2.1).mono
    rintro _ ⟨n,rfl⟩
    obtain ⟨q,rfl⟩ := onto n
    exact ⟨q,rfl⟩
  · intro h l bad
    rw [p]
    exact unique_extra X h l bad

#print axioms gen_closure
#print axioms group_fg
#print axioms problem_six_fixed
#print axioms problem_two_fixed
#print axioms family_strict
#print axioms family_core
#print axioms family_spectrum
#print axioms unique_extra
#print axioms indexed_exact
end UniversalCore.Light
