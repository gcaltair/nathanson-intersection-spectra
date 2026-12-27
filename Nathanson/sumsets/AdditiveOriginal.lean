import OriginalFormulation
import UniversalSections

/-!
The integer theorem directly in mathlib notation. Under Pointwise,
n • A is the n-fold sum of sets. The ambient additive law and the
intersection are fixed before the infinite index type is chosen.
-/
set_option autoImplicit false
namespace Nathanson
open scoped Pointwise
open ProductIntersections
universe u v
variable {G : Type u} [AddMonoid G] {Q : Type v}

abbrev asMul (G : Type u) [AddMonoid G] : Semigroup G where
  mul := (·+·)
  mul_assoc := add_assoc

theorem as_sumset (C : Set G) {h : Nat} (p : 0<h) :
    @power G (asMul G) C h = h • C := by
  let _ := asMul G
  cases h with
  | zero => omega
  | succ n =>
    induction n with
    | zero =>
      rw [one_nsmul]
      rfl
    | succ n ih =>
      rw [power,succ_nsmul,ih (by omega)]
      rfl

def SumSpectrum (A : Q → Set G) : Set Nat :=
  {h | 0<h ∧ h • (⋂ q, A q) = ⋂ q, h • A q}

theorem sum_spectrum (A : Q → Set G) : @Spectrum G Q (asMul G) A = SumSpectrum A := by
  apply Set.ext
  intro h
  by_cases p : 0<h
  · simp only [Spectrum,SumSpectrum,Set.mem_ofPred_eq,as_sumset _ p]
  · simp [Spectrum,SumSpectrum,p]

def SumH (Q : Type v) (C : Set G) : Set (Set Nat) :=
  {X | ∃ A : Q → Set G, (Set.range A).Infinite ∧ (⋂ q, A q)=C ∧ SumSpectrum A=X}

def SumHstar (C : Set G) : Set (Set Nat) :=
  {X | ∃ A : Nat → Set G, Chain A ∧ (⋂ q, A q)=C ∧ SumSpectrum A=X}

theorem sums_two {X : Set Nat} {C : Set G} :
    X ∈ SumH Q C ↔ General.InFamily Q (⟨(·+·),add_assoc⟩ : SemigroupOn G)
      (fun z => z ∈ C) (fun h => h ∈ X) := by
  rw [show SumH Q C = @H G (asMul G) Q C by
    simp only [H,SumH,sum_spectrum]]
  exact @two_iff G Q (asMul G) X C

theorem sums_six {X : Set Nat} {C : Set G} :
    X ∈ SumHstar C ↔ InFamily (⟨(·+·),add_assoc⟩ : SemigroupOn G)
      (fun z => z ∈ C) (fun h => h ∈ X) := by
  rw [show SumHstar C = @Hstar G (asMul G) C by
    simp only [Hstar,SumHstar,sum_spectrum]]
  exact @six_iff G (asMul G) X C

open IntegerEncoding
open ProductIntersections.Encoding (SpectrumAnalytic Complete SpectrumBorel)

def integerCore : Set Int := {z | IntegerEncoding.core z}
def spectra (A : Set (Set Nat)) : Bits → Prop := fun X => {h | X h} ∈ A

theorem int_chain (X : Set Nat) :
    X ∈ SumHstar integerCore ↔ IntegerEncoding.Good (fun h => h ∈ X) :=
  sums_six.trans integers_six

theorem int_indexed [Infinite Q] (X : Set Nat) :
    X ∈ SumH Q integerCore ↔ IntegerEncoding.Good (fun h => h ∈ X) :=
  sums_two.trans (integers_two (infinite_iff.mpr inferInstance))

theorem core_infinite : integerCore.Infinite := by
  intro finite
  apply unbounded_core
  have b : ∃ B, ∀ z ∈ integerCore, z.natAbs ≤ B := (finite.image Int.natAbs).bddAbove.imp
    fun _ p z e => p (Set.mem_image_of_mem Int.natAbs e)
  exact b

theorem int_main (Q : Type v) [Infinite Q] :
    SumH Q integerCore = SumHstar integerCore ∧
    Complete (spectra (SumHstar integerCore)) ∧ ¬ SpectrumBorel (spectra (SumHstar integerCore)) := by
  have eq : SumH Q integerCore = SumHstar integerCore :=
    Set.ext fun X => (int_indexed X).trans (int_chain X).symm
  have s : spectra (SumHstar integerCore) = InFamily addition IntegerEncoding.core :=
    funext fun X => propext ((int_chain {h | X h}).trans integers_six.symm)
  rw [s]
  exact ⟨eq,integer_six_complete,integer_six_complete.2.nonBorel⟩

theorem int_universal (P : Bits → Prop) :
    SpectrumAnalytic P ↔ ∃ B, ∀ F, P F ↔
      {h | orders B (side F) h} ∈ SumHstar integerCore := by
  rw [universal_sections]
  exact exists_congr fun B => forall_congr' fun F =>
    iff_congr Iff.rfl (integers_six.trans (int_chain {h | orders B (side F) h}).symm)

#print axioms as_sumset
#print axioms int_chain
#print axioms int_indexed
#print axioms core_infinite
#print axioms int_main
#print axioms int_universal
end Nathanson
