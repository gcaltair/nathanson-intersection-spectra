import CountableUpper
import FixedHard

/-!
The analytic upper bound is attained by a single countably infinite
commutative semigroup with a fixed one-element intersection, simultaneously
for all infinite index types and for decreasing sequences.
-/
set_option autoImplicit false
namespace ProductIntersections.Encoding
universe v

theorem complete_two {Q : Type v} (q : General.InfiniteType Q) :
    Complete (General.InFamily Q fixed point) :=
  ⟨upper_two element_inj q fixed point,hard_two q⟩

theorem complete_six : Complete (InFamily fixed point) :=
  ⟨upper_six element_inj fixed point,hard_six⟩

theorem fixed_example {Q : Type v} (q : General.InfiniteType Q) :
    ∃ m : SemigroupOn S, ∃ a : S, (∀ x y, m.op x y=m.op y x) ∧
      General.InfiniteType S ∧ (∃ f : S → Nat, Function.Injective f) ∧
      (General.InFamily Q m (fun z => z=a) = InFamily m (fun z => z=a)) ∧
      Complete (General.InFamily Q m (fun z => z=a)) ∧
      Complete (InFamily m (fun z => z=a)) := by
  refine ⟨fixed,GraphCode.base,fixed_comm,countably_infinite.2,countably_infinite.1,?_,
    complete_two q,complete_six⟩
  exact funext fun _ => propext ((fixed_two q).trans fixed_six.symm)

#print axioms complete_two
#print axioms complete_six
#print axioms fixed_example
end ProductIntersections.Encoding
