import JointChain

/-!
# Every required chain spectrum is realized by unit deletions

The witness consists of the core and the atoms on a single branch
above a moving threshold.
-/
set_option autoImplicit false
namespace Nathanson.Profiles
open ProductIntersections.Encoding Detector Detector.Item
universe u v

def UnitChain {S : Type u} [Semigroup S] (C : Set S) (X : Set Nat) : Prop :=
  ∃ A : Nat → Set S, (∀ i, ∃ x ∈ A i, A (i+1)=A i \ {x}) ∧
    (⋂ i, A i)=C ∧ Spectrum A=X

theorem deletion_chain {S : Type u} {A : Nat → Set S}
    (t : ∀ i, ∃ x ∈ A i, A (i+1)=A i \ {x}) : Chain A := by
  refine ⟨fun n => ?_,(change_iff _).mpr (fun i => ⟨i,le_rfl,?_⟩)⟩
  · rw [(t n).choose_spec.2]
    exact Set.sdiff_subset
  obtain ⟨x,g,s⟩ := t i
  intro f
  have w : x ∈ A (i+1) := f.symm ▸ g
  rw [s] at w
  exact w.2 rfl

theorem unit_mem {S : Type u} [Semigroup S] {C : Set S} {X : Set Nat}
    (p : UnitChain C X) : X∈Hstar C := by
  obtain ⟨A,t,c,h⟩ := p
  exact ⟨A,deletion_chain t,c,h⟩

namespace Setup
variable {P T : Set (Set Nat)} {X : Set Nat} (a : Setup P T) {z : Baire}
  {Q : Type v}

def lift (F : Q → Set a.Vertex) (q : Q) := enlarge a.rules (F q)

theorem pool_lift (F : Q → Set a.Vertex) (q : Q) : pool (a.lift F q)=F q :=
  pool_enlarge _ _

theorem lift_core {F : Q → Set a.Vertex} (p : ∀ v, ∃ i, v∉F i) :
    (⋂ i, a.lift F i)=core a.rules := by
  apply Set.Subset.antisymm
  · intro x g v e
    subst x
    obtain ⟨i,h⟩ := p v
    have t : v∈pool (a.lift F i) := Set.mem_iInter.mp g i
    rw [pool_lift] at t
    exact h t
  exact fun _ g => Set.mem_iInter.mpr fun _ => .inl g

theorem lift_report {F : Q → Set a.Vertex} (q : Q) (e : (⋂ i, a.lift F i)=core a.rules) :
    a.Report F (Spectrum (a.lift F)) := by
  have t := report q e
  simpa only [pool_lift] using t

def tailAt (z : Baire) (i : Nat) : Set a.Vertex :=
  {x | ∃ v : a.D.nodes, x=.left v ∧ ∃ j, i≤j ∧ v.val=cut z j}

theorem trail_core (z : Baire) :
    (⋂ i, a.lift (a.tailAt z) i)=core a.rules := by
  apply a.lift_core
  intro x
  cases x with
  | left v =>
    refine ⟨v.val.length+1,?_⟩
    rintro ⟨w,e,j,l,h⟩
    cases e
    have b := congrArg List.length h
    rw [length_cut] at b
    omega
  | _ => exact ⟨0,by simp [tailAt]⟩

variable {a}

theorem trail_erase (p : ∀ n, cut z n ∈ a.D.nodes) (i : Nat) :
    ∃ x ∈ a.lift (a.tailAt z) i,
      a.lift (a.tailAt z) (i+1)=a.lift (a.tailAt z) i \ {x} := by
  let v : a.D.nodes := ⟨_,p i⟩
  let x : Item a.rules := raw (.atom (.left v)) []
  have n : x ∉ a.lift (a.tailAt z) (i+1) := by
    intro h
    have w : Vertex.left v ∈ pool (a.lift (a.tailAt z) (i+1)) := h
    rw [pool_lift] at w
    obtain ⟨u,e,j,t,g⟩ := w
    cases e
    have l : (cut z i).length=(cut z j).length := congrArg List.length g
    rw [length_cut,length_cut] at l
    omega
  refine ⟨x,.inr ⟨_,⟨v,rfl,i,le_rfl,rfl⟩,rfl⟩,?_⟩
  apply Set.Subset.antisymm
  · intro y e
    refine ⟨?_,fun s => n ((Set.mem_singleton_iff.mp s) ▸ e)⟩
    rcases e with h|⟨b,⟨u,f,j,l,t⟩,g⟩
    · exact .inl h
    exact .inr ⟨b,⟨u,f,j,by omega,t⟩,g⟩
  rintro y ⟨g|⟨b,⟨u,rfl,j,l,t⟩,rfl⟩,d⟩
  · exact .inl g
  have ij : i≠j := by
    rintro rfl
    have e : u=v := Subtype.ext t
    exact d (by rw [e]; exact rfl)
  exact .inr ⟨_,⟨u,rfl,j,by omega,t⟩,rfl⟩

theorem trail_left (p : ∀ n, cut z n ∈ a.D.nodes) : a.L (a.tailAt z) = a.D.Path z := by
  ext u
  constructor
  · intro t
    obtain ⟨v,⟨w,e,j,_,s⟩,h⟩ := t 0
    cases e
    rw [s] at h
    exact ⟨_,(TreeCode.precut h).2⟩
  rintro ⟨i,r⟩ q
  refine ⟨⟨_,p (i+q)⟩,⟨_,rfl,_,Nat.le_add_left q i,rfl⟩,?_⟩
  rw [r]
  exact ⟨by simp,coherent _ _ _⟩

theorem trail_line (a : Setup P T) (z : Baire) : ¬a.Wide (a.tailAt z) := by
  intro f
  obtain ⟨x,⟨u,rfl,i,_,e⟩,y,⟨v,rfl,j,_,t⟩,_,g⟩ := f 0
  exact g u v rfl rfl (by rw [e,t]; exact coherent _ _ _)

theorem unit_realization (a : Setup P T) (t : X∈P) : UnitChain (core a.rules) X := by
  obtain ⟨z,p,h⟩ := a.D.path X t
  have c := a.trail_core z
  refine ⟨a.lift (a.tailAt z),trail_erase p,c,?_⟩
  have v := vanishes (deletion_chain (trail_erase p)) c
  simp only [pool_lift] at v
  rw [(a.lift_report 0 c).read_left v.mild (a.trail_line z) v.no_right,trail_left p]
  exact a.D.merge_path p h (a.small.valid _ t).1

theorem exact_chain (a : Setup P T) : Hstar (core a.rules)=P :=
  Set.Subset.antisymm a.chain_subset (fun _ t => unit_mem (a.unit_realization t))

#print axioms unit_realization
#print axioms exact_chain
end Setup
end Nathanson.Profiles
