import JointFiring

/-!
# The exact failure formula on a family of sets

The pair of global tests distinguishes the two least spectra. Each of
the remaining tests is local to a node of one of the two trees or to
a particular incompatible pair.
-/
set_option autoImplicit false
namespace Nathanson.Profiles.Setup
open ProductIntersections.Encoding Detector
universe v
variable {P T : Set (Set Nat)} (a : Setup P T) {Q : Type v}

def L (F : Q → Set a.Vertex) : Set a.D.nodes := {u | ∀ q, a.Above (F q) u}
def R (F : Q → Set a.Vertex) : Set a.E.nodes := {u | ∀ q, a.Picked (F q) u}
def Severe (F : Q → Set a.Vertex) : Prop :=
  (∀ q, a.Marked (F q)) ∨ (∃ u v, a.Contrary u v ∧ ∀ q, a.Divided (F q) u v)
def Wide (F : Q → Set a.Vertex) : Prop := ∀ q, a.Mixed (F q)

structure Report (F : Q → Set a.Vertex) (X : Set Nat) : Prop where
  zero : 0∉X
  one : 1∈X
  failure : ∀ n, n+2∉X ↔
    (n+2∉a.M ∧ a.Severe F) ∨ (n+2∉a.N ∧ a.Wide F) ∨
    (∃ u ∈ a.L F, n+2∉a.D.stamp u.val) ∨ (∃ u ∈ a.R F, n+2∉a.E.stamp u.val)

variable {a} {F : Q → Set a.Vertex} {X : Set Nat}

theorem formula (q₀ : Q) (x : 0∉X) (y : 1∈X)
    (f : ∀ n, n+2∉X ↔ ∃ j, ∀ q, Fires a.rules (F q) (n,j)) :
    a.Report F X := by
  refine ⟨x,y,fun n => ?_⟩
  rw [f]
  constructor
  · rintro ⟨j,t⟩
    cases j with
    | global =>
      rcases (fires_global n).mp (t q₀) with ⟨h,_⟩|⟨h,g,_⟩
      · refine .inr (.inl ⟨h,fun q => ?_⟩)
        exact ((fires_global n).mp (t q)).elim And.right (fun r => False.elim (h r.1))
      exact .inl ⟨g,.inl fun q => ((fires_global n).mp (t q)).elim
        (fun r => False.elim (r.1 h)) (fun r => r.2.2)⟩
    | branch u =>
      exact .inr (.inr (.inl ⟨u,fun q => ((fires_branch _ _).mp (t q)).2,
        ((fires_branch _ _).mp (t q₀)).1⟩))
    | pick u =>
      exact .inr (.inr (.inr ⟨u,fun q => ((fires_pick _ _).mp (t q)).2,
        ((fires_pick _ _).mp (t q₀)).1⟩))
    | split u v =>
      have b := (fires_split _ _ _).mp (t q₀)
      exact .inl ⟨b.1,.inr ⟨u,v,b.2.1,fun q => ((fires_split _ _ _).mp (t q)).2.2⟩⟩
  rintro (⟨g,h|⟨u,v,p,e⟩⟩|⟨h,e⟩|⟨u,e,h⟩|⟨u,e,h⟩)
  · refine ⟨.global,fun q => (fires_global _).mpr ?_⟩
    by_cases t : n+2∈a.N
    · exact .inr ⟨t,g,h q⟩
    exact .inl ⟨t,marked_mixed (h q)⟩
  · exact ⟨.split u v,fun q => (fires_split _ _ _).mpr ⟨g,p,e q⟩⟩
  · exact ⟨.global,fun q => (fires_global _).mpr (.inl ⟨h,e q⟩)⟩
  · exact ⟨.branch u,fun q => (fires_branch _ _).mpr ⟨h,e q⟩⟩
  exact ⟨.pick u,fun q => (fires_pick _ _).mpr ⟨h,e q⟩⟩

theorem report (q₀ : Q) {A : Q → Set (Item a.rules)} (c : (⋂ q, A q) = core a.rules) :
    a.Report (fun q => pool (A q)) (Spectrum A) :=
  formula q₀ (fun g => Nat.lt_irrefl _ g.1) ⟨Nat.zero_lt_one,rfl⟩ (failure q₀ c)

theorem right_line (e : ¬a.Severe F) : a.E.Line (a.R F) := by
  have h {u v : a.E.nodes} (x : u∈a.R F) (y : v∈a.R F) (p : num u.val < num v.val) :
      Consistent u.val v.val := by
    by_contra c
    refine e (.inr ⟨u,v,⟨p,c⟩,fun q => ?_⟩)
    rcases x q with d|⟨_,i⟩
    · exact .inl d
    rcases y q with d|⟨_,j⟩
    · exact .inl d
    exact .inr ⟨i,j⟩
  intro u x v y
  rcases lt_trichotomy (num u.val) (num v.val) with p|p|p
  · exact h x y p
  · rw [num_injective p]
    exact (self_pre _).2
  exact consistent_symm (h y x p)

theorem compatible {U : Set a.Vertex} {u v : a.D.nodes}
    (d : ¬a.Mixed U) (p : .left u ∈ U) (q : .left v ∈ U) : Consistent u.val v.val := by
  by_contra h
  refine d ⟨_,p,_,q,?_,?_⟩
  · intro e
    cases e
    exact h (self_pre _).2
  intro s t g l
  cases g
  cases l
  exact h

theorem left_line (e : ¬a.Wide F) : a.D.Line (a.L F) := by
  obtain ⟨q,h⟩ := Classical.not_forall.mp e
  intro u x v y
  obtain ⟨s,p,g⟩ := x q
  obtain ⟨t,r,l⟩ := y q
  exact g.consistent l (compatible h p r)

theorem wide_right (w : a.Wide F) (p : (a.R F).Nonempty) : a.Severe F := by
  obtain ⟨u,f⟩ := p
  refine .inl fun q => ?_
  obtain ⟨x,g,y,h,t⟩ := w q
  exact marked_of_two ((f q).imp_right And.left) g h t.1

theorem both_labels (l : (a.L F).Nonempty) (p : (a.R F).Nonempty) : a.Severe F := by
  obtain ⟨u,f⟩ := p
  obtain ⟨v,g⟩ := l
  refine .inl fun q => ?_
  obtain ⟨i,b,_⟩ := g q
  rcases f q with w|⟨w,_⟩
  · exact marked_of_two (.inl w) w b (by simp)
  exact marked_of_two (.inr w) w b (by simp)

#print axioms report
#print axioms right_line
#print axioms left_line
end Nathanson.Profiles.Setup
