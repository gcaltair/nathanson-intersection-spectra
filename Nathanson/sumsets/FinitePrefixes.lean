import UniversalSections

/-!
A concrete obstruction to a compactness test on the target orders.
Every finite cut of the impossible target agrees with a realizable one.
-/
set_option autoImplicit false
namespace IntegerEncoding
open ProductIntersections.Encoding
universe v

/-- For a tested word, its first entry is a bound on its length. -/
def overlong (j : Nat) := ∃ v, num v=j ∧ ev v 0 < v.length

theorem trace_bounded (F : Bits) :
    Trace overlong F ↔ ∃ N, ∀ n, F n → n<N := by
  constructor
  · rintro ⟨x,g⟩
    refine ⟨x 0,fun n t => ?_⟩
    apply Classical.byContradiction
    intro k
    apply g n t
    exact ⟨_,rfl,by rw [length_cut,ev_cut _ (by omega)]; omega⟩
  · rintro ⟨N,t⟩
    refine ⟨fun _ => N,?_⟩
    rintro n u ⟨v,e,w⟩
    obtain rfl := num_injective e
    rw [length_cut,ev_cut _ (by omega)] at w
    have := t _ u
    omega

def limitOrders := orders overlong (fun _ => True)

theorem limit_failure : ¬ Good limitOrders := by
  intro g
  obtain ⟨N,p⟩ := (trace_bounded _).mp (section_test.mp g)
  exact Nat.lt_irrefl _ (p N trivial)

theorem near_limit (N : Nat) : ∃ X, Good X ∧ ∀ h, h ≤ N → (X h ↔ limitOrders h) := by
  refine ⟨orders overlong (fun n => n<N),section_test.mpr ((trace_bounded _).mpr
    ⟨N,fun _ => id⟩),?_⟩
  intro h l
  unfold limitOrders
  rw [orders_formula,orders_formula]
  exact and_congr Iff.rfl (and_congr (forall_congr' fun n =>
    ⟨fun p e _ => p e (by omega),fun q e _ => q e trivial⟩) Iff.rfl)

theorem no_finite_cut {Q : Type v} (q : ProductIntersections.General.InfiniteType Q) :
    ¬ ProductIntersections.InFamily addition core limitOrders ∧
    ¬ ProductIntersections.General.InFamily Q addition core limitOrders ∧
    ∀ N, ∃ X, ProductIntersections.InFamily addition core X ∧
      ProductIntersections.General.InFamily Q addition core X ∧
      ∀ h, h ≤ N → (X h ↔ limitOrders h) := by
  refine ⟨fun t => limit_failure (integers_six.mp t),
    fun t => limit_failure ((integers_two q).mp t),fun N => ?_⟩
  obtain ⟨X,p,e⟩ := near_limit N
  exact ⟨X,integers_six.mpr p,(integers_two q).mpr p,e⟩

#print axioms trace_bounded
#print axioms no_finite_cut
end IntegerEncoding
