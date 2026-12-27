import ProfileTree

/-!
# Reading any line of compatible labels

A bounded line gives its last label or all positive orders. Even if
intermediate nodes are missing, an unbounded line gives the intersection
on a complete branch. This distinction allows two different families
to be specified on one semigroup.
-/
set_option autoImplicit false
namespace Nathanson.Profiles
open ProductIntersections.Encoding
variable {P T : Set (Set Nat)} {M N X : Set Nat} {u v w : List Nat}

theorem self_pre (u : List Nat) : Pre u u := ⟨le_rfl,fun _ _ _ => rfl⟩
theorem consistent_symm (g : Consistent u v) : Consistent v u :=
  fun _ t l => (g _ l t).symm

theorem Pre.consistent {u' v' : List Nat}
    (l : Pre u u') (m : Pre v v') (b : Consistent u' v') : Consistent u v := by
  intro i x y
  have c := x.trans_le l.1
  have d := y.trans_le m.1
  exact (l.2 i x c).trans ((b i c d).trans (m.2 i y d).symm)

theorem Pre.trans (l : Pre u v) (m : Pre v w) : Pre u w :=
  ⟨l.1.trans m.1,fun _ h k => (l.2 _ h (h.trans_le l.1)).trans (m.2 _ (h.trans_le l.1) k)⟩

theorem consistent_eq (g : Consistent u v) (m : u.length=v.length) : u=v := by
  refine (cut_ev u).symm.trans (?_ : cut (ev u) u.length = v)
  rw [m]
  exact (cut_congr (fun i t => g i (by omega) t)).trans (cut_ev v)

namespace Diagram
variable {D : Diagram P N T} {z : Baire}

def Line (D : Diagram P N T) (W : Set D.nodes) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, Consistent u.val v.val

def Long (D : Diagram P N T) (W : Set D.nodes) : Prop :=
  ∀ n, ∃ u ∈ W, n ≤ u.val.length

def Merge (D : Diagram P N T) (W : Set D.nodes) : Set Nat :=
  {h | 0<h ∧ ∀ u ∈ W, h ∈ D.stamp u.val}

def Path (D : Diagram P N T) (z : Baire) : Set D.nodes :=
  {u | ∃ n, u.val = cut z n}

variable {W : Set D.nodes}

theorem merge_path (D : Diagram P N T) (p : ∀ n, cut z n ∈ D.nodes)
    (l : (⋂ n, D.stamp (cut z n))=X) (x : 0∉X) : D.Merge (D.Path z)=X := by
  ext h
  constructor
  · intro t
    rw [←l]
    exact Set.mem_iInter.mpr fun n => t.2 ⟨_,p n⟩ ⟨n,rfl⟩
  · intro t
    refine ⟨Nat.pos_of_ne_zero (fun e => x (e ▸ t)),?_⟩
    intro u f
    obtain ⟨n,d⟩ := f
    rw [←l] at t
    rw [d]
    exact Set.mem_iInter.mp t n

theorem path_line (D : Diagram P N T) (z : Baire) : D.Line (D.Path z) := by
  rintro u ⟨n,e⟩ v ⟨m,f⟩
  rw [e,f]
  exact coherent _ _ _

theorem limits (b : Base P N) (t : D.Line W) (l : D.Long W) :
    D.Merge W ∈ P := by
  let f n := (l n).choose
  have e (n : Nat) : f n ∈ W := (l n).choose_spec.1
  have h (n : Nat) : n ≤ (f n).val.length := (l n).choose_spec.2
  let z : Baire := fun i => ev (f (i+1)).val i
  have a (v : D.nodes) (s : v ∈ W) (n : Nat) (g : n≤v.val.length) :
      Pre (cut z n) v.val := by
    refine ⟨by rwa [length_cut],?_⟩
    intro i u c
    rw [length_cut] at u
    rw [ev_cut z u]
    exact t _ (e (i+1)) _ s i (h (i+1)) c
  have p := D.limit z (fun n => D.down _ _ (a _ (e n) n (h n)) (f n).property)
  have eq : D.Merge W = ⋂ n, D.stamp (cut z n) := by
    ext k
    constructor
    · intro q
      exact Set.mem_iInter.mpr fun n =>
        D.mono _ _ (a _ (e n) n (h n)) (f n).property (q.2 _ (e n))
    intro q
    refine ⟨TreeCode.positive b p q,?_⟩
    intro u s
    have r : cut z u.val.length=u.val :=
      consistent_eq (a u s _ le_rfl).2 (length_cut _ _)
    exact r ▸ Set.mem_iInter.mp q u.val.length
  rwa [eq]

theorem read_line (b : Base P N) (bt : Base T M) (sub : P ⊆ T)
    (full : AllPos ∈ T) (t : D.Line W) : D.Merge W ∈ T := by
  by_cases l : D.Long W
  · exact sub (limits b t l)
  obtain ⟨n,h⟩ := Classical.not_forall.mp l
  let F k := ∃ u ∈ W, u.val.length=k
  have bound (k : Nat) (p : F k) : k<n := by
    obtain ⟨u,e,rfl⟩ := p
    exact Nat.lt_of_not_ge fun s => h ⟨u,e,s⟩
  rcases IntegerEncoding.bounded_last bound with a|⟨m,⟨u,s,rfl⟩,e⟩
  · have eq : D.Merge W = AllPos :=
      Set.ext fun _ => ⟨And.left,fun g => ⟨g,fun v f => False.elim (a _ ⟨v,f,rfl⟩)⟩⟩
    rwa [eq]
  · have good := D.internal u.val u.property
    have eq : D.Merge W = D.stamp u.val := by
      refine Set.Subset.antisymm (fun _ w => w.2 u s) ?_
      intro k g
      refine ⟨TreeCode.positive bt good g,?_⟩
      intro v f
      have p : Pre v.val u.val := ⟨e _ ⟨v,f,rfl⟩,t _ f _ s⟩
      exact D.mono _ _ p u.property g
    rwa [eq]

theorem first_order (D : Diagram P N T) (b : Base P N) (W : Set D.nodes) :
    1 ∈ D.Merge W :=
  ⟨Nat.zero_lt_one,fun u _ => D.low _ u.property (b.valid _ b.least).2⟩

theorem merge_failure (D : Diagram P N T) (W : Set D.nodes) (n : Nat) :
    n+2 ∉ D.Merge W ↔ ∃ u ∈ W, n+2∉D.stamp u.val := by
  simp [Merge]

#print axioms limits
#print axioms read_line
end Diagram
end Nathanson.Profiles
