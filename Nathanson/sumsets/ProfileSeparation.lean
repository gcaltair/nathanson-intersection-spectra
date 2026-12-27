import ProfileClassification

/-!
# Closed families separating the two classification theorems

Take the minimum {1}, the set of all positive orders and all selectors
that choose one of each pair {2k+2,2k+3}. The selectors are incomparable.
Every internal approximation has to include the target itself once
the first pair is settled. An explicit diagonal defeats every list.
-/
set_option autoImplicit false
namespace Nathanson.Profiles
open ProductIntersections.Encoding
universe v
namespace Selectors

def PicksOne (X : Set Nat) :=
  ∀ i, (2*i+2 ∈ X ∧ 2*i+3 ∉ X) ∨ (2*i+2 ∉ X ∧ 2*i+3 ∈ X)

def family : Set (Set Nat) :=
  {X | 0 ∉ X ∧ 1 ∈ X ∧ (X={1} ∨ X=AllPos ∨ PicksOne X)}

theorem closed_bit (n : Nat) : IsClosed {x : Cantor | x n = true} :=
  isClosed_eq (continuous_apply n) continuous_const

theorem closed_off (n : Nat) : IsClosed {x : Cantor | ¬x n = true} := by
  have h : {x : Cantor | ¬x n = true} = {x : Cantor | x n = false} := by
    ext x
    simp
  rw [h]
  exact isClosed_eq (continuous_apply n) continuous_const

theorem closed_point (X : Set Nat) : IsClosed {x : Cantor | {i | x i=true} = X} := by
  have e : {x : Cantor | {i | x i=true}=X} = ⋂ i, {x : Cantor | x i=true ↔ i ∈ X} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    exact Set.ext_iff
  rw [e]
  refine isClosed_iInter fun i => ?_
  by_cases a : i ∈ X
  · simp only [a,iff_true]
    exact closed_bit i
  simp only [a,iff_false]
  exact closed_off i

theorem closed_choose : IsClosed {x : Cantor | PicksOne {i | x i=true}} := by
  rw [show {x : Cantor | PicksOne {i | x i=true}} = ⋂ i,
      {x : Cantor | (x (2*i+2)=true ∧ ¬x (2*i+3)=true) ∨
        (¬x (2*i+2)=true ∧ x (2*i+3)=true)} by ext; simp [PicksOne]]
  exact isClosed_iInter fun i => ((closed_bit _).inter (closed_off _)).union
    ((closed_off _).inter (closed_bit _))

theorem closed : IsClosed (space family) :=
  (closed_off 0).inter ((closed_bit 1).inter
    ((closed_point {1}).union ((closed_point AllPos).union closed_choose)))

theorem base : Base family {1} := by
  have a := (closed.preimage binary_continuous).analyticSet.image_of_continuous binary_continuous
  rw [Set.image_preimage_eq _ binary_surj] at a
  refine ⟨a,⟨by simp,rfl,.inl rfl⟩,?_,fun _ p => ⟨p.1,p.2.1⟩⟩
  exact fun X h => Set.singleton_subset_iff.mpr h.2.1

theorem top : AllPos ∈ family :=
  ⟨Nat.lt_irrefl _,Nat.zero_lt_one,.inr (.inl rfl)⟩

def opposite (B : Nat → Set Nat) : Set Nat :=
  {h | h=1 ∨ ∃ i, (h=2*i+2 ∧ 2*i+2 ∉ B i) ∨ (h=2*i+3 ∧ 2*i+2 ∈ B i)}

variable (B : Nat → Set Nat)

theorem even (i : Nat) : 2*i+2 ∈ opposite B ↔ 2*i+2 ∉ B i := by
  constructor
  · rintro (t|⟨j,(⟨e,h⟩|⟨e,_⟩)⟩)
    · omega
    · rwa [show j=i by omega] at h
    · omega
  exact fun p => .inr ⟨i,.inl ⟨rfl,p⟩⟩

theorem odd (i : Nat) : 2*i+3 ∈ opposite B ↔ 2*i+2 ∈ B i := by
  constructor
  · rintro (t|⟨j,(⟨e,_⟩|⟨e,h⟩)⟩)
    · omega
    · omega
    · rwa [show j=i by omega] at h
  exact fun p => .inr ⟨i,.inr ⟨rfl,p⟩⟩

theorem choice : PicksOne (opposite B) := by
  intro i
  rw [even,odd]
  tauto

theorem mem : opposite B ∈ family := by
  refine ⟨?_,.inl rfl,.inr (.inr (choice B))⟩
  rintro (h|⟨i,(⟨h,_⟩|⟨h,_⟩)⟩) <;> omega

theorem no_list : ¬ Internal family := by
  rintro ⟨_,B,h,a⟩
  obtain ⟨f,_,g,t⟩ := a _ (mem B)
  let i := f 4
  have s : opposite B ⊆ B i := g _
  have p : PicksOne (B i) := by
    rcases (h i).2.2 with e|e|u
    · rw [e] at s
      rcases choice B 0 with l|l
      · exact False.elim (by simpa using s l.1)
      · exact False.elim (by simpa using s l.2)
    · have two : 2 ∈ opposite B := t 4 2 (by decide) (e.symm ▸ (by decide : 0 < 2))
      have three : 3 ∈ opposite B := t 4 3 (by decide) (e.symm ▸ (by decide : 0 < 3))
      rcases choice B 0 with l|l
      · exact False.elim (l.2 three)
      · exact False.elim (l.1 two)
    exact u
  rcases p i with l|l
  · exact l.2 (s ((odd B i).mpr l.1))
  exact l.1 (s ((even B i).mpr l.1))

theorem separation (Q : Type v) [Infinite Q] :
    IsClosed (space family) ∧ AllPos ∈ family ∧ ByChains family ∧ ¬ByIndex Q family := by
  refine ⟨closed,top,(class_six _).mpr (.inr ⟨_,base⟩),fun h => ?_⟩
  exact no_list (((class_equiv Q _).mp h).2 ⟨_,top⟩)

#print axioms closed
#print axioms no_list
#print axioms separation
end Selectors
end Nathanson.Profiles
