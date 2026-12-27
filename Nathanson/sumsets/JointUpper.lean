import JointReport

/-! The only possible indexed spectra are the prescribed ones. -/
set_option autoImplicit false
namespace Nathanson.Profiles.Setup
open ProductIntersections.Encoding Detector
universe v
variable {P T : Set (Set Nat)} {a : Setup P T} {Q : Type v}
  {F : Q → Set a.Vertex} {X Y : Set Nat}

namespace Report
theorem eq_of_failures (r : a.Report F X) (z : 0∉Y) (o : 1∈Y)
    (p : ∀ n, n+2∉X ↔ n+2∉Y) : X=Y := by
  ext k
  match k with
  | 0 => exact iff_of_false r.zero z
  | 1 => exact iff_of_true r.one o
  | n+2 => exact not_iff_not.mp (p n)

theorem at_smallest (r : a.Report F X) (s : a.Severe F) : X=a.M := by
  obtain ⟨z,o⟩ := a.big.valid _ a.big.least
  refine r.eq_of_failures z o (fun n => ?_)
  rw [r.failure]
  constructor
  · rintro (⟨h,_⟩|⟨h,_⟩|⟨u,_,h⟩|⟨u,_,h⟩) p
    · exact h p
    · exact h (a.lower p)
    · exact h (a.D.low _ u.property (a.lower p))
    exact h (a.E.low _ u.property p)
  exact fun h => .inl ⟨h,s⟩

theorem at_least_chain (r : a.Report F X) (s : ¬a.Severe F) (w : a.Wide F) : X=a.N := by
  obtain ⟨z,o⟩ := a.small.valid _ a.small.least
  refine r.eq_of_failures z o (fun n => ?_)
  rw [r.failure]
  constructor
  · rintro (⟨_,h⟩|⟨h,_⟩|⟨u,_,h⟩|⟨u,f,_⟩) p
    · exact s h
    · exact h p
    · exact h (a.D.low _ u.property p)
    exact s (wide_right w ⟨_,f⟩)
  exact fun h => .inr (.inl ⟨h,w⟩)

theorem read_right (r : a.Report F X) (s : ¬a.Severe F) (p : (a.R F).Nonempty) :
    X=a.E.Merge (a.R F) := by
  refine r.eq_of_failures (fun t => Nat.lt_irrefl _ t.1) (a.E.first_order a.big _) (fun n => ?_)
  rw [r.failure,Diagram.merge_failure]
  constructor
  · rintro (⟨_,h⟩|⟨_,h⟩|⟨u,f,_⟩|h)
    · exact False.elim (s h)
    · exact False.elim (s (wide_right h p))
    · exact False.elim (s (both_labels ⟨_,f⟩ p))
    exact h
  exact fun h => .inr (.inr (.inr h))

theorem read_left (r : a.Report F X) (s : ¬a.Severe F) (w : ¬a.Wide F)
    (p : ¬(a.R F).Nonempty) : X=a.D.Merge (a.L F) := by
  refine r.eq_of_failures (fun t => Nat.lt_irrefl _ t.1) (a.D.first_order a.small _) (fun n => ?_)
  rw [r.failure,Diagram.merge_failure]
  constructor
  · rintro (⟨_,h⟩|⟨_,h⟩|h|⟨_,f,_⟩)
    · exact False.elim (s h)
    · exact False.elim (w h)
    · exact h
    exact False.elim (p ⟨_,f⟩)
  exact fun h => .inr (.inr (.inl h))

theorem indexed (r : a.Report F X) : X∈T := by
  by_cases s : a.Severe F
  · rw [r.at_smallest s]
    exact a.big.least
  by_cases w : a.Wide F
  · rw [r.at_least_chain s w]
    exact a.sub a.small.least
  by_cases p : (a.R F).Nonempty
  · rw [r.read_right s p]
    exact Diagram.read_line a.big a.big (Set.Subset.refl _) a.top (right_line s)
  rw [r.read_left s w p]
  exact Diagram.read_line a.small a.big a.sub a.top (left_line w)
end Report

theorem indexed_subset (a : Setup P T) (Q : Type v) [Infinite Q] :
    H Q (core a.rules) ⊆ T := by
  rintro _ ⟨A,_,c,rfl⟩
  exact (report (Classical.arbitrary Q) c).indexed

#print axioms indexed_subset
end Nathanson.Profiles.Setup
