import JointNil
import ProfileSeparation

/-!
# Countable families, independence of complexity, and finite examples

All the realizations have zero for any product with a repeated factor.
The two-set realization even has a fixed first member.
-/
set_option autoImplicit false
namespace Nathanson.Profiles
open MeasureTheory ProductIntersections.Encoding
universe v
variable {P T : Set (Set Nat)} {X M N : Set Nat}

theorem approximation_iff (P : Set (Set Nat)) (B : Nat → Set Nat) :
    Approximates P B ↔ ∀ X ∈ P, ∃ f : Nat → Nat, Antitone (B ∘ f) ∧ X=⋂ i, B (f i) := by
  constructor
  · intro t X p
    obtain ⟨f,d,a,c⟩ := t X p
    refine ⟨f,fun i j h => d _ _ h,Set.Subset.antisymm (Set.subset_iInter a) ?_⟩
    exact fun h l => c (h+1) h (by omega) (Set.mem_iInter.mp l _)
  intro a X p
  obtain ⟨f,d,rfl⟩ := a X p
  have g : ∀ i, ∃ j, i∈B (f j) → i∈⋂ k, B (f k) := by
    intro i
    by_cases h : ∀ j, i∈B (f j)
    · exact ⟨0,fun _ => Set.mem_iInter.mpr h⟩
    obtain ⟨j,t⟩ := Classical.not_forall.mp h
    exact ⟨j,fun b => False.elim (t b)⟩
  let n : Nat → Nat := Nat.rec 0 (fun i k => k+(g i).choose)
  have e (i : Nat) : n (i+1)=n i+(g i).choose := rfl
  have m : Monotone n := monotone_nat_of_le_succ (fun i => by rw [e]; omega)
  refine ⟨f ∘ n,fun _ _ u => d (m u),fun i => Set.iInter_subset _ (n i),?_⟩
  intro i h u t
  exact (g h).choose_spec (d ((Nat.le_add_left _ (n h)).trans (m u)) t)

theorem countable_analytic (p : P.Countable) : AnalyticSet (space P) := by
  have i : Function.Injective (fun x : Cantor => {h | x h=true}) := by
    intro x y e
    funext h
    have a : x h=true ↔ y h=true := Set.ext_iff.mp e h
    cases hx : x h <;> cases hy : y h <;> simp_all
  have b : (space P).Countable := p.preimage i
  have c := (b.measurableSet.preimage binary_continuous.measurable).analyticSet.image_of_continuous
    binary_continuous
  rwa [Set.image_preimage_eq _ binary_surj] at c

theorem countable_internal (p : P.Countable) (a : AllPos∈P) : Internal P := by
  obtain ⟨B,rfl⟩ := p.exists_eq_range ⟨_,a⟩
  refine ⟨a,B,fun i => ⟨i,rfl⟩,?_⟩
  rintro _ ⟨n,rfl⟩
  exact ⟨fun _ => n,fun _ _ _ => Set.Subset.rfl,fun _ => Set.Subset.rfl,
    fun _ _ _ => id⟩

theorem countable_model (p : P.Countable) (q : T.Countable)
    (s : P ⊆ T) (h : T ⊆ Legal) (a : AllPos∈T)
    (n : N∈P) (l : ∀ Y∈P, N ⊆ Y) (m : M∈T) (k : ∀ Y∈T, M ⊆ Y) :
    Restricted.{v} P T :=
  restricted_iff.mpr ⟨⟨N,countable_analytic p,n,l,fun _ e => h (s e)⟩,
    ⟨M,countable_analytic q,m,k,fun _ e => h e⟩,countable_internal q a,s⟩

theorem fixed_top (b : Base T M) (i : Internal T) : Restricted.{v} {AllPos} T := by
  refine restricted_iff.mpr ⟨⟨AllPos,countable_analytic (Set.countable_singleton _),rfl,
    ?_,?_⟩,⟨_,b⟩,i,Set.singleton_subset_iff.mpr i.1⟩
  · rintro _ rfl
    exact Set.Subset.rfl
  rintro _ rfl
  exact ⟨Nat.lt_irrefl _,Nat.zero_lt_one⟩

theorem fixed_all (b : Base P N) : Restricted.{v} P Legal :=
  restricted_iff.mpr ⟨⟨_,b⟩,⟨_,legal_base⟩,legal_internal,fun _ t => b.valid _ t⟩

def Difficult (P : Set (Set Nat)) : Prop :=
  AnalyticSet (space P) ∧
    (∀ A : Set (Nat → Nat), AnalyticSet A →
      ∃ f : (Nat → Nat) → (Nat → Bool), Continuous f ∧ A=f ⁻¹' space P) ∧
    ¬ MeasurableSet (space P) ∧ ¬ MeasurableSet (AllEven ∩ space P)

theorem opposite_complexities :
    ∃ P, Difficult P ∧ Restricted.{v} {AllPos} P ∧ Restricted.{v} P Legal := by
  let U := SumHstar integerCore
  obtain ⟨_,e,g,h,_,n,z⟩ := integer_complexity Nat
  have s : ByIndex Nat U := by
    exact ⟨Int,asMul Int,integerCore,inferInstance,
      (show @H Int (asMul Int) Nat integerCore=SumH Nat integerCore by
        simp only [H,SumH,sum_spectrum]).trans e⟩
  rcases (class_two _ _).mp s with d|⟨⟨_,b⟩,t⟩
  · apply False.elim
    apply n
    change U=∅ at d
    change MeasurableSet (space U)
    rw [d]
    simp [space]
  exact ⟨U,⟨g,h,n,z⟩,fixed_top b t,fixed_all b⟩

#print axioms approximation_iff
#print axioms countable_model
#print axioms opposite_complexities
end Nathanson.Profiles
