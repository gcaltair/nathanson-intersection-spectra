import IntegerClassification
import CountableUpper

/-!
Both families are complete analytic for a single fixed subset of the
additive integers. The reduction only uses targets containing every
positive even order. No parameter of the core depends on the input.
-/
set_option autoImplicit false
namespace IntegerEncoding
open ProductIntersections.Encoding
open ProductIntersections.GraphCode (Late)
open ProductIntersections (InFamily)
universe v

def stretch (X : Nat → Prop) (i : Nat) :=
  0<i ∧ ∀ h, 3 ≤ h → i=2*h+1 → X h

variable {X : Nat → Prop} {Q : Type v} {T : ProductIntersections.Family (List Nat)}

theorem even_ok (n : Nat) : stretch X (2*n+2) :=
  ⟨by omega,fun _ _ _ => by omega⟩

theorem stretched_late {h : Nat} (p : Late X h) : ¬ stretch X (2*h+1) :=
  fun t => p.2 (t.2 h p.1 rfl)

theorem weight_ok (a b : Tag) : stretch X (weight a+weight b) := by
  unfold weight
  exact ⟨by omega,fun _ _ _ => by omega⟩

theorem to_tags (p : Good (stretch X)) : Selected X := by
  obtain ⟨_,_,M,g⟩ := p
  have pick (h : Nat) : ∃ a : Tag, Late X h → M a ∧ height a=h := by
    by_cases k : Late X h
    · have u : Under (stretch X) (2*h+1) := ⟨2*h+2,by omega,even_ok h⟩
      rcases g.cover _ (by omega) (stretched_late k) u with ⟨t,v,e⟩|⟨t,w,_,e⟩
      · unfold weight at e
        exact ⟨t,fun _ => ⟨v,by omega⟩⟩
      · unfold weight at e; omega
    exact ⟨.ban 0,fun q => False.elim (k q)⟩
  refine ⟨fun h => (pick h).choose,fun h k => ((pick h).choose_spec k).2,?_⟩
  intro h i u v
  apply Classical.byContradiction
  intro b
  exact g.double _ _ ((pick h).choose_spec u).1 ((pick i).choose_spec v).1 b (weight_ok _ _)

theorem from_tags (p : Selected X) : Good (stretch X) := by
  obtain ⟨a,legal,meet⟩ := p
  let M := fun t => ∃ h, Late X h ∧ t=a h
  refine ⟨fun z => Nat.lt_irrefl _ z.1,⟨by omega,fun _ _ _ => by omega⟩,M,?_⟩
  constructor
  · rintro _ ⟨h,u,rfl⟩
    unfold weight
    rw [legal h u]
    exact stretched_late u
  · rintro _ _ ⟨h,u,rfl⟩ ⟨i,v,rfl⟩ n
    exact False.elim (n (meet h i u v))
  · intro i pos bad _
    have fail : ¬ ∀ h, 3 ≤ h → i=2*h+1 → X h := fun v => bad ⟨pos,v⟩
    obtain ⟨h,q⟩ := Classical.not_forall.mp fail
    have ge : 3 ≤ h := Classical.byContradiction fun b => q fun l => False.elim (b l)
    have e : i=2*h+1 := Classical.byContradiction fun b => q fun _ l => False.elim (b l)
    have u : Late X h := ⟨ge,fun t => q fun _ _ => t⟩
    exact .inl ⟨a h,⟨h,u,rfl⟩,by unfold weight; rw [legal h u,e]⟩

theorem stretch_iff : Good (stretch X) ↔ Selected X := ⟨to_tags,from_tags⟩

theorem code_iff : Good (stretch (target T)) ↔ HasPath T :=
  stretch_iff.trans ⟨tag_path,path_tag⟩

def EvenOrders (X : Nat → Prop) := ∀ n, X (2*n+2)

theorem hard_via_even {A : (Nat → Prop) → Prop}
    (same : ∀ X, EvenOrders X → (A X ↔ Good X)) : Hard A := by
  intro P p
  obtain ⟨R,t⟩ := analytic_iff_prefix.mp p
  let tree (x : Baire) (v : List Nat) := R (cut x v.length) v
  refine ⟨fun x => stretch (target (tree x)),?_,?_⟩
  · intro n x y h
    have g (u w : Baire) (q : Agree n u w) :
        stretch (target (tree u)) n → stretch (target (tree w)) n := by
      intro e
      refine ⟨e.1,fun i l r => ?_⟩
      rcases e.2 i l r with a|a|⟨v,a,b⟩
      · exact .inl a
      · exact .inr (.inl a)
      · have k := num_bound v
        have d := cut_congr (q.short (show v.length ≤ n by omega))
        exact .inr (.inr ⟨v,a,by unfold tree; rw [←d]; exact b⟩)
    exact ⟨g x y h,g y x fun i z => (h i z).symm⟩
  · intro x
    rw [same _ (fun n => even_ok n),code_iff,t]
    simp only [HasPath,tree,ProductIntersections.Encoding.length_cut]

theorem hard_good : Hard Good := hard_via_even fun _ _ => Iff.rfl

theorem hard_even : Hard (fun X => EvenOrders X ∧ Good X) :=
  hard_via_even fun _ e => ⟨fun g => g.2,fun u => ⟨e,u⟩⟩

#print axioms hard_even

theorem integer_two_path (q : ProductIntersections.General.InfiniteType Q) :
    ProductIntersections.General.InFamily Q addition core (stretch (target T)) ↔ HasPath T :=
  (integers_two q).trans code_iff

theorem integer_six_path :
    InFamily addition core (stretch (target T)) ↔ HasPath T :=
  integers_six.trans code_iff

theorem integer_two_complete (q : ProductIntersections.General.InfiniteType Q) :
    Complete (ProductIntersections.General.InFamily Q addition core) := by
  refine ⟨upper_two int_inj q addition core,?_⟩
  rw [show ProductIntersections.General.InFamily Q addition core = Good by
    exact funext fun _ => propext (integers_two q)]
  exact hard_good

theorem integer_six_complete : Complete (InFamily addition core) := by
  refine ⟨upper_six int_inj addition core,?_⟩
  rw [show InFamily addition core = Good by exact funext fun _ => propext integers_six]
  exact hard_good

theorem maximal_complexity (q : ProductIntersections.General.InfiniteType Q) :
    (ProductIntersections.General.InFamily Q addition core = InFamily addition core) ∧
    Complete (ProductIntersections.General.InFamily Q addition core) ∧
    Complete (InFamily addition core) ∧
    ¬ SpectrumBorel (ProductIntersections.General.InFamily Q addition core) ∧
    ¬ SpectrumBorel (InFamily addition core) ∧
    ¬ SpectrumAnalytic (fun X => ¬ InFamily addition core X) :=
  ⟨funext fun _ => propext ((integers_two q).trans integers_six.symm),
    integer_two_complete q,integer_six_complete,
    (integer_two_complete q).2.nonBorel,integer_six_complete.2.nonBorel,
    integer_six_complete.2.complement⟩

#print axioms integer_two_path
#print axioms integer_six_path
#print axioms maximal_complexity
end IntegerEncoding
