import BinaryWitness
import JointLeft

/-!
# Every indexed spectrum in the construction has a two-set witness

One pool contains only the wildcard. The other pool consists of the
gate and a whole branch of the second tree. The original infinite
variation requirement is restored by adjoining co-singletons.
-/
set_option autoImplicit false
namespace Nathanson.Profiles
open ProductIntersections.Encoding Detector Detector.Item
universe v
variable {P T : Set (Set Nat)} {X : Set Nat}

namespace Setup
variable (a : Setup P T) {z : Baire}

def double (z : Baire) : Bool → Set a.Vertex
| false => {.wild}
| true => {.gate} ∪ Vertex.right '' a.E.Path z

theorem double_core (z : Baire) : (⋂ i, a.lift (a.double z) i) = core a.rules := by
  apply a.lift_core
  intro x
  by_cases w : x=.wild
  · exact ⟨true,by simp [double,w]⟩
  exact ⟨false,w⟩

theorem double_mild (z : Baire) : ¬ a.Severe (a.double z) := by
  rintro (p|⟨u,v,c,t⟩)
  · obtain ⟨x,g,y,h,d,_⟩ := p false
    exact d ((Set.mem_singleton_iff.mp g).trans (Set.mem_singleton_iff.mp h).symm)
  have q := t true
  simp [Divided,double] at q
  exact c.2 (a.E.path_line z _ q.1 _ q.2)

theorem double_right (z : Baire) : a.R (a.double z)=a.E.Path z := by
  ext u
  constructor
  · intro t
    have h := t true
    simpa [Picked,double] using h
  intro t j
  cases j <;> simp [Picked,double,t]

theorem double_realization (h : X∈T) :
    ∃ z, Spectrum (a.lift (a.double z))=X := by
  obtain ⟨z,p,t⟩ := a.E.path X h
  have c := a.double_core z
  refine ⟨z,?_⟩
  have n : (a.R (a.double z)).Nonempty := by
    rw [double_right]
    exact ⟨⟨_,p 0⟩,0,rfl⟩
  rw [(a.lift_report false c).read_right (a.double_mild z) n,double_right]
  exact a.E.merge_path p t (a.big.valid _ h).1

theorem pair_realization (h : X∈T) : X∈Binary (core a.rules) := by
  obtain ⟨z,g⟩ := a.double_realization h
  exact ⟨_,a.double_core z,g⟩

theorem many_outside : (Set.univ \ core a.rules).Infinite := by
  have p := a.unit_realization a.small.least
  exact (Nathanson.problem_two.mp (chains_indexed Nat (unit_mem p))).1

theorem exact_indexed (Q : Type v) [Infinite Q] : H Q (core a.rules)=T :=
  Set.Subset.antisymm (a.indexed_subset Q)
    (fun _ t => binary_indexed Q a.many_outside (a.pair_realization t))

theorem exact_binary : Binary (core a.rules)=T :=
  Set.Subset.antisymm ((binary_indexed Nat a.many_outside).trans (a.indexed_subset Nat))
    (fun _ t => a.pair_realization t)

#print axioms binary_indexed
#print axioms exact_binary
#print axioms exact_indexed
end Setup
end Nathanson.Profiles
