import CoverCriteria

/-!
On the distinguished square values of our construction, the class of
jointly avoidable sets is exactly the downward closure of the given
set system. Thus infinite obstructions cannot simply be ignored.
-/
set_option autoImplicit false
namespace ProductIntersections.Covers
open E
universe u v
variable {I : Type u} {J : Type v} {D : J → I → Prop} {F : Family I}

def pairs (F : Family I) (k : Nat) (x : E I J) :=
  k=2 ∧ ∃ i, F i ∧ x=pair i

def cubeTarget (_ : Nat) : E I J := cube

theorem avoidance_iff :
    General.Independent (mul D) core X cubeTarget (pairs F) ↔ ∃ j, ∀ i, F i → D j i := by
  constructor
  · rintro ⟨L,s,u⟩
    have w := s.cover (C:=core) (h:=3) ⟨by omega,fun e => e.2 rfl⟩
    obtain ⟨j,t,_⟩ := needs_atom w (by simp [cubeTarget])
    refine ⟨j.1,fun i p => forced (fun _ b => .inl b) ?_ t⟩
    refine u 2 (pair i) ⟨⟨by omega,by omega⟩,?_⟩ ⟨rfl,i,p,rfl⟩
    intro e
    have := core_trivial (by omega) e
    contradiction
  · rintro ⟨j,r⟩
    let P : Family (Key J) := fun k => k=(j,0)
    have w (h : Nat) (o : Omitted X h) : Word (mul D) (stage P) h (cubeTarget h) := by
      have e : h=3 := Classical.byContradiction fun g => o.2 ⟨o.1,g⟩
      subst h
      exact cube_word (j:=(j,0)) (stage_atom.mpr rfl)
    obtain ⟨L,s,g⟩ := General.select_inside (fun _ f => .inl f) w
    refine ⟨L,s,?_⟩
    rintro _ _ _ ⟨rfl,i,p,rfl⟩ t
    rcases square_shape (t.mono g) with f|⟨_,_,f⟩|⟨a,k,e,no,b⟩
    · contradiction
    · contradiction
    obtain rfl := E.pair.inj b
    change k=(j,0) at e
    subst k
    exact no (r _ p)

theorem obstruction_iff :
    General.Blocked (mul D) core X cubeTarget (pairs F) [] ↔ ¬ ∃ j, ∀ i, F i → D j i := by
  rw [← avoidance_iff,← General.unblocked_iff]
  exact ⟨fun p e => e p,Classical.byContradiction⟩

theorem separation {Q : Type v} (q : General.InfiniteType Q) :
    General.InFamily Q (law (fun j i : Nat => j=i)) core X ∧
    ¬ InFamily (law (fun j i : Nat => j=i)) core X := by
  rw [cover_iff q,eventual_iff]
  constructor
  · obtain ⟨g,s⟩ := General.split_index q
    refine ⟨fun a => Sum.elim (fun _ => 0) id (g a),fun i => ?_⟩
    obtain ⟨a,p⟩ := s (.inr i)
    exact ⟨a,by simp [p]⟩
  · rintro ⟨f,p⟩
    obtain ⟨m,b⟩ := p 0
    obtain ⟨n,c⟩ := p 1
    have e := b (m+n) (by omega)
    have d := c (m+n) (by omega)
    omega

def boundedSet (j i : Nat) := i≤j

theorem genuine_infinite_edge :
    General.Blocked (mul boundedSet) core X cubeTarget (pairs (fun _ => True)) [] ∧
    ∀ L : List Nat,
      ¬ General.Blocked (mul boundedSet) core X cubeTarget (pairs (fun i => i ∈ L)) [] := by
  constructor
  · rw [obstruction_iff]
    rintro ⟨j,t⟩
    exact Nat.not_succ_le_self j (t (j+1) trivial)
  · intro L
    apply General.unblocked_iff.mpr
    apply avoidance_iff.mpr
    induction L with
    | nil => exact ⟨0,by simp⟩
    | cons a L ih =>
      obtain ⟨j,t⟩ := ih
      refine ⟨j+a,fun i e => ?_⟩
      unfold boundedSet
      rcases List.mem_cons.mp e with rfl|g
      · omega
      have u : i≤j := t i g
      omega

#print axioms obstruction_iff
#print axioms separation
#print axioms genuine_infinite_edge
end ProductIntersections.Covers
