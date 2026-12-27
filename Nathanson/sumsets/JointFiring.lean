import JointRules

/-! Reading the four kinds of labels from a single set of vertices. -/
set_option autoImplicit false
namespace Nathanson.Profiles.Setup
open ProductIntersections.Encoding Detector
variable {P T : Set (Set Nat)} (a : Setup P T)

def Mixed (U : Set a.Vertex) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, a.Clash x y
def Marked (U : Set a.Vertex) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, a.Extra x y
def Above (U : Set a.Vertex) (u : a.D.nodes) : Prop :=
  ∃ v, Vertex.left v ∈ U ∧ Pre u.val v.val
def Picked (U : Set a.Vertex) (u : a.E.nodes) : Prop :=
  .wild ∈ U ∨ (.gate ∈ U ∧ .right u ∈ U)
def Divided (U : Set a.Vertex) (u v : a.E.nodes) : Prop :=
  .wild ∈ U ∨ (.right u ∈ U ∧ .right v ∈ U)

variable {a} {x y : a.Vertex} {U : Set a.Vertex}

theorem clash_symm (s : a.Clash x y) : a.Clash y x :=
  ⟨Ne.symm s.1,fun u v e f t => s.2 v u f e (consistent_symm t)⟩

theorem extra_symm (s : a.Extra x y) : a.Extra y x :=
  ⟨Ne.symm s.1,by have := s.2; tauto⟩

theorem extra_clash (s : a.Extra x y) : a.Clash x y := by
  refine ⟨s.1,?_⟩
  rintro u v rfl rfl
  obtain ⟨_,e⟩ := s
  simp at e

theorem marked_mixed (s : a.Marked U) : a.Mixed U := by
  obtain ⟨x,f,y,g,t⟩ := s
  exact ⟨x,f,y,g,extra_clash t⟩

theorem marked_of_two (t : Vertex.wild ∈ U ∨ Vertex.gate ∈ U)
    (p : x∈U) (q : y∈U) (n : x≠y) : a.Marked U := by
  have a₀ : ∃ z ∈ U, z=.wild ∨ z=.gate := t.elim (fun h => ⟨_,h,.inl rfl⟩)
    (fun h => ⟨_,h,.inr rfl⟩)
  obtain ⟨z,b,w⟩ := a₀
  have r : ∃ v ∈ U, z≠v := by
    by_cases u : z=x
    · exact ⟨y,q,u.symm ▸ n⟩
    exact ⟨x,p,u⟩
  obtain ⟨v,h,l⟩ := r
  exact ⟨z,b,v,h,l,w.elim Or.inl (fun m => .inr (.inl m))⟩

theorem orient {R : a.Vertex → a.Vertex → Prop}
    (sym : ∀ x y, R x y → R y x) (ne : ∀ x y, R x y → x≠y)
    (t : ∃ x ∈ U, ∃ y ∈ U, R x y) :
    ∃ x ∈ U, ∃ y ∈ U, a.code y < a.code x ∧ R x y := by
  obtain ⟨x,p,y,q,w⟩ := t
  rcases lt_or_gt_of_ne (a.code_inj.ne (ne _ _ w)) with s|s
  · exact ⟨_,q,_,p,s,sym _ _ w⟩
  exact ⟨_,p,_,q,s,w⟩

theorem fires_global (n : Nat) :
    Fires a.rules U (n,.global) ↔
      (n+2 ∉ a.N ∧ a.Mixed U) ∨ (n+2 ∈ a.N ∧ n+2 ∉ a.M ∧ a.Marked U) := by
  constructor
  · rintro (⟨x,_,p⟩|⟨x,p,y,q,h⟩)
    · exact False.elim p
    rcases h.2 with ⟨t,e⟩|⟨t,d,e⟩
    · exact .inl ⟨t,x,p,y,q,e⟩
    exact .inr ⟨t,d,x,p,y,q,e⟩
  rintro (⟨t,w⟩|⟨t,d,w⟩)
  · obtain ⟨x,p,y,q,s,e⟩ := orient (R:=a.Clash) (fun _ _ => clash_symm) (fun _ _ h => h.1) w
    exact .inr ⟨x,p,y,q,s,.inl ⟨t,e⟩⟩
  obtain ⟨x,p,y,q,s,e⟩ := orient (R:=a.Extra) (fun _ _ => extra_symm) (fun _ _ h => h.1) w
  exact .inr ⟨x,p,y,q,s,.inr ⟨t,d,e⟩⟩

theorem fires_branch (n : Nat) (u : a.D.nodes) :
    Fires a.rules U (n,.branch u) ↔ n+2∉a.D.stamp u.val ∧ a.Above U u := by
  constructor
  · rintro (⟨x,h,t⟩|⟨_,_,_,_,f⟩)
    · cases x with
      | left v => exact ⟨t.1,v,h,t.2⟩
      | _ => exact False.elim t
    exact False.elim f
  rintro ⟨g,v,t,e⟩
  exact .inl ⟨_,t,g,e⟩

theorem fires_pick (n : Nat) (u : a.E.nodes) :
    Fires a.rules U (n,.pick u) ↔ n+2∉a.E.stamp u.val ∧ a.Picked U u := by
  constructor
  · rintro (⟨x,h,t⟩|⟨x,p,y,q,f⟩)
    · cases x with
      | wild => exact ⟨t,.inl h⟩
      | _ => exact False.elim t
    obtain ⟨g,rfl,rfl⟩ := f
    exact ⟨g,.inr ⟨p,q⟩⟩
  rintro ⟨g,h|⟨p,q⟩⟩
  · exact .inl ⟨_,h,g⟩
  exact .inr ⟨_,p,_,q,g,rfl,rfl⟩

theorem fires_split (n : Nat) (u v : a.E.nodes) :
    Fires a.rules U (n,.split u v) ↔
      n+2∉a.M ∧ a.Contrary u v ∧ a.Divided U u v := by
  constructor
  · rintro (⟨x,h,t⟩|⟨x,p,y,q,f⟩)
    · cases x with
      | wild => exact ⟨t.1,t.2,.inl h⟩
      | _ => exact False.elim t
    obtain ⟨g,z,rfl,rfl⟩ := f
    exact ⟨g,z,.inr ⟨p,q⟩⟩
  rintro ⟨g,z,h|⟨p,q⟩⟩
  · exact .inl ⟨_,h,g,z⟩
  exact .inr ⟨_,p,_,q,g,z,rfl,rfl⟩

#print axioms fires_global
#print axioms fires_pick
end Nathanson.Profiles.Setup
