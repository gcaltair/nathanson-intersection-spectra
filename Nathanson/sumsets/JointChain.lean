import JointUpper

/-!
# Why the second tree cannot produce a new decreasing spectrum

The gate and wildcard eventually disappear. Each particular pair of
incompatible right vertices also disappears. Unless the least chain
spectrum is forced, some member is already an infinite line of left
vertices. Every subsequent member is cofinal on the same branch.
-/
set_option autoImplicit false
namespace Nathanson.Profiles.Setup
open ProductIntersections.Encoding Detector Detector.Item
variable {P T : Set (Set Nat)} {a : Setup P T} {U : Set a.Vertex}
  {F : Nat → Set a.Vertex} {A : Nat → Set (Item a.rules)}

structure Vanishing (a : Setup P T) (F : Nat → Set a.Vertex) : Prop where
  down : Antitone F
  lost : ∀ x, ∃ i, x∉F i
  large : ∀ i, (F i).Infinite

theorem vanishes (p : Chain A) (c : (⋂ i, A i)=core a.rules) :
    a.Vanishing (fun i => pool (A i)) := by
  have g := ProductIntersections.original_chain.mp ((chain_iff A).mp p)
  have m : ProductIntersections.HasCore (fun i z => z∈A i)
      (fun x => x ∈ core a.rules) := by
    intro z
    exact (show z ∈ core a.rules ↔ ∀ i, z∈A i by rw [←c,Set.mem_iInter])
  refine ⟨fun _ _ e _ b => g.1 _ _ e _ b,?_,?_⟩
  · intro v
    exact Classical.not_forall.mp fun h => no_atom _ _ ((m _).mpr h)
  intro q
  have u : {x | x∈A q ∧ x∉core a.rules}.Infinite :=
    (unbounded_iff _).mp (g.unbounded m q)
  intro f
  apply u
  apply (f.image (fun v => (raw (.atom v) [] : Item a.rules))).subset
  rintro x ⟨h,z⟩
  apply Classical.byContradiction
  intro e
  exact z (fun v y => e ⟨v,by change Detector.Item.raw (.atom v) [] ∈ A q; rwa [←y],y.symm⟩)

theorem left_only (d : ¬a.Mixed U) (l : U.Infinite)
    {x : a.Vertex} (p : x∈U) : ∃ u, x=.left u := by
  by_contra h
  obtain ⟨y,g,t⟩ := l.exists_notMem_finite (Set.finite_singleton x)
  exact d ⟨x,p,y,g,fun e => t e.symm,fun u _ e => False.elim (h ⟨u,e⟩)⟩

theorem long_pool (d : ¬a.Mixed U) (l : U.Infinite) (n : Nat) :
    ∃ u : a.D.nodes, .left u∈U ∧ n≤u.val.length := by
  let W := {u : a.D.nodes | Vertex.left u ∈ U}
  have i : W.Infinite := by
    intro t
    apply l
    apply (t.image Vertex.left).subset
    intro x g
    obtain ⟨v,rfl⟩ := left_only d l g
    exact ⟨v,g,rfl⟩
  let f : a.D.nodes → Nat := fun v => v.val.length
  have inj : Set.InjOn f W :=
    fun _ p _ q e => Subtype.ext (consistent_eq (compatible d p q) e)
  obtain ⟨_,⟨v,g,rfl⟩,t⟩ := (i.image inj).exists_notMem_finite (List.range n).finite_toSet
  exact ⟨v,g,Nat.le_of_not_gt fun h => t (List.mem_range.mpr h)⟩

namespace Vanishing
theorem lost_pair (p : a.Vanishing F) (x y : a.Vertex) :
    ∃ i, x∉F i ∧ y∉F i := by
  obtain ⟨i,f⟩ := p.lost x
  obtain ⟨j,g⟩ := p.lost y
  exact ⟨max i j,fun h => f (p.down (le_max_left i j) h),
    fun h => g (p.down (le_max_right i j) h)⟩

theorem mild (p : a.Vanishing F) : ¬a.Severe F := by
  rintro (w|⟨u,_,_,t⟩)
  · obtain ⟨q,h,g⟩ := p.lost_pair .wild .gate
    obtain ⟨x,b,y,c,_,e|e|e|e⟩ := w q
    · exact h (e ▸ b)
    · exact g (e ▸ b)
    · exact h (e ▸ c)
    exact g (e ▸ c)
  obtain ⟨q,h,g⟩ := p.lost_pair .wild (.right u)
  exact (t q).elim h (fun j => g j.1)

theorem no_right (p : a.Vanishing F) : ¬(a.R F).Nonempty := by
  rintro ⟨_,g⟩
  obtain ⟨q,h,b⟩ := p.lost_pair .wild .gate
  exact (g q).elim h (fun j => b j.1)

theorem cofinal (p : a.Vanishing F) (w : ¬a.Wide F) : a.D.Long (a.L F) := by
  obtain ⟨q,d⟩ := Classical.not_forall.mp w
  intro n
  obtain ⟨v,b,j⟩ := long_pool d (p.large q) n
  refine ⟨v,?_,j⟩
  intro i
  rcases le_total i q with h|h
  · exact ⟨_,p.down h b,self_pre _⟩
  have t : ¬a.Mixed (F i) := by
    rintro ⟨x,g,y,e,r⟩
    exact d ⟨x,p.down h g,y,p.down h e,r⟩
  obtain ⟨u,g,l⟩ := long_pool t (p.large i) v.val.length
  exact ⟨_,g,l,compatible d b (p.down h g)⟩
end Vanishing

theorem chain_subset (a : Setup P T) : Hstar (core a.rules) ⊆ P := by
  rintro _ ⟨B,p,c,rfl⟩
  have r := report 0 c
  have t := vanishes p c
  by_cases h : a.Wide (fun i => pool (B i))
  · rw [r.at_least_chain t.mild h]
    exact a.small.least
  rw [r.read_left t.mild h t.no_right]
  exact Diagram.limits a.small (left_line h) (t.cofinal h)

#print axioms vanishes
#print axioms chain_subset
end Nathanson.Profiles.Setup
