import AdditiveOriginal
import PolishBridge

/-!
All main complexity statements in mathlib's product topology on
ℕ → Bool, using AnalyticSet and MeasurableSet (Borel). Cantor
coordinates are numbered from zero and the order zero is excluded.
-/
set_option autoImplicit false
namespace Nathanson
open MeasureTheory ProductIntersections.Encoding
open IntegerEncoding
universe u v

def space (A : Set (Set Nat)) : Set Cantor := {x | {i | x i=true} ∈ A}

theorem indexed_analytic {S : Type u} [Semigroup S] [Countable S]
    (Q : Type v) [Infinite Q] (C : Set S) : AnalyticSet (space (H Q C)) := by
  obtain ⟨f,j⟩ := Countable.exists_injective_nat S
  have e : spectra (H Q C) = ProductIntersections.General.InFamily Q (law S) (fun z => z ∈ C) :=
    funext fun X => propext (two_iff (Q:=Q) (C:=C) (X:={h | X h}))
  change AnalyticSet (asCantor (spectra (H Q C)))
  rw [e]
  exact (cantor_equivalence _).mp (upper_two j (infinite_iff.mpr inferInstance) _ _)

theorem chain_analytic {S : Type u} [Semigroup S] [Countable S] (C : Set S) :
    AnalyticSet (space (Hstar C)) := by
  obtain ⟨f,j⟩ := Countable.exists_injective_nat S
  have e : spectra (Hstar C) = ProductIntersections.InFamily (law S) (fun z => z ∈ C) :=
    funext fun X => propext (six_iff (C:=C) (X:={h | X h}))
  change AnalyticSet (asCantor (spectra (Hstar C)))
  rw [e]
  exact (cantor_equivalence _).mp (upper_six j _ _)

def AllEven : Set Cantor := {x | ∀ n, x (2*n+2)=true}

theorem space_integer : space (SumHstar integerCore) = asCantor IntegerEncoding.Good :=
  Set.ext fun x => int_chain {i | x i=true}

theorem integer_complexity (Q : Type v) [Infinite Q] :
    integerCore.Infinite ∧ SumH Q integerCore = SumHstar integerCore ∧
    AnalyticSet (space (SumHstar integerCore)) ∧
    (∀ A : Set (Nat → Nat), AnalyticSet A →
      ∃ f : (Nat → Nat) → (Nat → Bool), Continuous f ∧
        A = f ⁻¹' space (SumHstar integerCore)) ∧
    ¬ AnalyticSet (space (SumHstar integerCore))ᶜ ∧
    ¬ MeasurableSet (space (SumHstar integerCore)) ∧
    ¬ MeasurableSet (AllEven ∩ space (SumHstar integerCore)) := by
  have j : SpectrumAnalytic IntegerEncoding.Good := by
    rw [← show ProductIntersections.InFamily addition core = IntegerEncoding.Good by
      exact funext fun _ => propext integers_six]
    exact integer_six_complete.1
  rw [space_integer]
  exact ⟨core_infinite,(int_main Q).1,(cantor_equivalence _).mp j,hard_standard hard_good,
    fun t => hard_good.complement ((cantor_equivalence _).mpr t),
    nonmeasurable hard_good,nonmeasurable hard_even⟩

noncomputable def record (F : Bits) : Cantor := by
  classical
  exact fun h => decide (F h)

theorem record_read (u : Cantor) : record (readBits u) = u := by
  funext i
  cases e : u i <;> simp [readBits,record,e]

theorem read_record (F : Bits) : readBits (record F) = F := by
  funext i
  apply propext
  simp [readBits,record]

theorem cantorian_sections (A : Set Cantor) :
    AnalyticSet A ↔ ∃ B, ∀ u : Cantor, u ∈ A ↔
      {h | orders B (side (readBits u)) h} ∈ SumHstar integerCore := by
  let P (F : Bits) := record F ∈ A
  have e : asCantor P = A := Set.ext fun u => by simp [P,asCantor,record_read]
  have t : AnalyticSet A ↔ SpectrumAnalytic P := by
    rw [cantor_equivalence,e]
  rw [t,int_universal]
  constructor
  · rintro ⟨B,g⟩
    exact ⟨B,fun u => by simpa only [P,record_read] using g (readBits u)⟩
  · rintro ⟨B,g⟩
    exact ⟨B,fun F => by simpa only [P,read_record] using g (record F)⟩

#print axioms indexed_analytic
#print axioms chain_analytic
#print axioms integer_complexity
#print axioms cantorian_sections
end Nathanson

namespace Nathanson
open MeasureTheory ProductIntersections.Encoding IntegerEncoding
theorem integer_even_complete :
    AnalyticSet (AllEven ∩ space (SumHstar integerCore)) ∧
    (∀ A : Set (Nat → Nat), AnalyticSet A →
      ∃ f : (Nat → Nat) → (Nat → Bool), Continuous f ∧
        A = f ⁻¹' (AllEven ∩ space (SumHstar integerCore))) ∧
    ¬ AnalyticSet (AllEven ∩ space (SumHstar integerCore))ᶜ := by
  rw [space_integer]
  let P : Nat → Baire → Prop
    | 0 => fun x => IntegerEncoding.Good (bits x)
    | n + 1 => fun x => bits x (2*n+2)
  have q : ∀ n, Analytic (P n) := by
    intro n
    cases n with
    | zero =>
      have j := (integer_complexity Nat).2.2.1
      rw [space_integer] at j
      exact (cantor_equivalence _).mpr j
    | succ n =>
      exact (Borel.bit (2*n+2)).both.1
  have u : SpectrumAnalytic (fun X => EvenOrders X ∧ IntegerEncoding.Good X) := by
    apply (Analytic.inter q).congr
    intro x
    exact ⟨fun h => ⟨fun n => h (n+1),h 0⟩,fun h n =>
      match n with
      | 0 => h.2
      | i+1 => h.1 i⟩
  exact ⟨(cantor_equivalence _).mp u, hard_standard hard_even,
    fun t => hard_even.complement ((cantor_equivalence _).mpr t)⟩
#print axioms integer_even_complete
end Nathanson
