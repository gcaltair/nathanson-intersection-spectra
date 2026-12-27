import ScalarRunRows
import Mathlib.Data.Finset.Max

/-!
# Searching only for necessary witnesses

At a failed order i with a later success j, a chosen common sum x must
satisfy x + (j−i)C ⊆ jC. It suffices to use the first later success for
this filter. At all other positions the dummy value zero suffices.

The depth-first search uses a continuation. There is no enumeration of
functions on an infinite domain.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar.Run
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G]
  {C : Finset G} {Y : Finset Nat} {n h k : Nat} {w : Nat → G} {x : G}

def window (Y : Finset Nat) (i : Nat) := Y.filter (fun j => i≤j)

theorem window_iff : (window Y h).Nonempty ↔ Below Y h := by
  simp only [Finset.Nonempty,window,Finset.mem_filter,Below,Finset.mem_coe]

abbrev Active (Y : Finset Nat) (i : Nat) :=
  1< i ∧ i∉Y ∧ (window Y i).Nonempty

def firstAfter (Y : Finset Nat) (i : Nat) : Nat :=
  if h : (window Y i).Nonempty then (window Y i).min' h else 0

theorem firstAfter_mem (g : Active Y h) :
    firstAfter Y h ∈ Y ∧ h ≤ firstAfter Y h := by
  have u := (window Y h).min'_mem g.2.2
  rw [firstAfter,dite_eq_left g.2.2]
  exact Finset.mem_filter.mp u

theorem firstAfter_le (g : Active Y h) (t : k∈Y) (r : h≤k) :
    firstAfter Y h ≤ k := by
  rw [firstAfter,dite_eq_left g.2.2]
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨t,r⟩)

theorem Active.bound (g : Active Y h) (l : (Y:Set Nat)⊆upto n) : h≤n :=
  (firstAfter_mem g).2.trans (l (firstAfter_mem g).1)

/-- Every option is a possible extra value, before accounting for the
interaction between choices made at different orders. -/
def options (C : Finset G) (Y : Finset Nat) (h : Nat) : Finset G :=
  if Active Y h then
    let j := firstAfter Y h
    let top := sums C j
    let small := sums C h
    let tail := sums C (j-h)
    (top \ small).filter (fun x => ∀ y∈tail, x+y∈top)
  else {0}

theorem option_iff (g : Active Y h) :
    x∈options C Y h ↔
    (x∈Sums (C:Set G) (firstAfter Y h) ∧ x∉Sums (C:Set G) h) ∧
    ∀ y∈Sums (C:Set G) (firstAfter Y h-h), x+y∈Sums (C:Set G) (firstAfter Y h) := by
  simp only [options,ite_eq_left g,Finset.mem_filter,Finset.mem_sdiff,mem_sums]

theorem option_off (g : ¬Active Y h) : x∈options C Y h ↔ x=0 := by
  simp only [options,ite_eq_right g,Finset.mem_singleton]

/-- Produce a finite table for the given seed requests. -/
def seeds (C : Finset G) (Y : Finset Nat) (w : Nat → G) (h : Nat) : Finset G :=
  if h=1 then C else if Active Y h then {w h} else ∅

omit [AddCommGroup G] [DecidableEq G] in
theorem view_seeds (o : 1∈Y) :
    view (seeds C Y w) = Seed C Y w := by
  funext i
  ext y
  by_cases a : i=1
  · subst i
    have b : Below Y 1 := ⟨1,o,le_rfl⟩
    simp [view,seeds,Seed,Requests,b]
  simp only [view,seeds,ite_eq_right a,Finset.mem_coe,Seed,Requests,
    Set.mem_ofPred_eq]
  by_cases g : Active Y i
  · simp only [ite_eq_left g,Finset.mem_singleton]
    exact ⟨fun v => ⟨window_iff.mp g.2.2,.inr ⟨g.1,g.2.1,v⟩⟩,
      fun v => (v.2.resolve_left (fun b => a b.1)).2.2⟩
  rw [ite_eq_right g]
  refine ⟨fun t => (Finset.notMem_empty _ t).elim,?_⟩
  rintro ⟨l,⟨u,_⟩|⟨i1,s,_⟩⟩
  · exact (a u).elim
  exact (g ⟨i1,s,window_iff.mpr l⟩).elim

def someTrue (S : Finset G) (f : G → Bool) : Bool := decide (∃x∈S, f x = true)

/-- The values at orders above n have already been fixed in w. -/
def visit (V : Nat → Finset G) (accept : (Nat → G) → Bool) :
    Nat → (Nat → G) → Bool
  | 0, w => accept w
  | n+1, w =>
    someTrue (V (n+1)) (fun x => visit V accept n (fun i => if i=n+1 then x else w i))

omit [AddCommGroup G] [DecidableEq G] in
theorem visit_iff {V : Nat → Finset G} {accept : (Nat → G) → Bool} :
    visit V accept n w = true ↔
    ∃ v : Nat → G, (∀ i, 0< i → i≤n → v i∈V i) ∧
      (∀ i, i=0 ∨ n< i → v i=w i) ∧ accept v = true := by
  induction n generalizing w with
  | zero =>
    rw [visit]
    refine ⟨fun t => ⟨w,fun _ h k => False.elim (by omega),fun _ _ => rfl,t⟩,?_⟩
    rintro ⟨v,_,a,t⟩
    rw [←show v=w from funext fun i => a i (by omega)]
    exact t
  | succ n ih =>
    rw [visit,someTrue,decide_eq_true_eq]
    constructor
    · rintro ⟨x,m,q⟩
      obtain ⟨v,u,a,t⟩ := ih.mp q
      have k : v (n+1)=x := by rw [a _ (by omega),ite_eq_left rfl]
      refine ⟨v,?_,?_,t⟩
      · intro i p b
        rcases Nat.eq_or_lt_of_le b with rfl|r
        · exact k.symm ▸ m
        exact u i p (by omega)
      intro i b
      rw [a i (by omega),ite_eq_right (by omega)]
    rintro ⟨v,u,a,t⟩
    refine ⟨v (n+1),u _ (by omega) le_rfl,ih.mpr ⟨v,fun i p b => u i p (by omega),?_,t⟩⟩
    intro i b
    by_cases q : i=n+1
    · rw [ite_eq_left q,q]
    rw [ite_eq_right q]
    exact a i (by omega)

def search (C : Finset G) (n : Nat) (Y : Finset Nat)
    (check : (Nat → Finset G) → Bool) : Bool :=
  decide (0∉Y ∧ 1∈Y) && visit (options C Y) (fun v => check (seeds C Y v)) n (fun _ => 0)

theorem chosen (s : 0∈C) (l : (Y:Set Nat)⊆upto n)
    (g : 0∉Y ∧ 1∈Y)
    (r : ∀ i, 0< i → i≤n → w i∈options C Y i)
    (t : ∀ i, i=0 ∨ n< i → w i=0) : w∈Picks C Y n := by
  refine ⟨g.1,g.2,?_,fun i p => t i (.inr p),?_⟩
  · intro i
    by_cases a : Active Y i
    · have p := (option_iff a).mp (r _ (by have := a.1; omega) (a.bound l))
      exact pad_zero s p.1.1 (l (firstAfter_mem a).1)
    have m : w i=0 := by
      rcases le_or_gt i n with b|b
      · by_cases j : 0< i
        · exact (option_off a).mp (r i j b)
        exact t i (by omega)
      exact t i (.inr b)
    rw [m]
    exact pad_zero s (sums_zero _) (Nat.zero_le _)
  intro i b p q
  have a : Active Y i := ⟨p,q,window_iff.mpr b⟩
  exact ((option_iff a).mp (r i (by omega) (a.bound l))).1.2

theorem required_option (s : 0∈C) (p : w∈Picks C Y n)
    (c : Clean C Y (Rows 0 (Seed C Y w) ∅)) (a : Active Y h) :
    w h∈options C Y h := by
  have u : Gen (Seed C Y w) 0 ∅ h (w h) :=
    .given ⟨window_iff.mp a.2.2,.inr ⟨a.1,a.2.1,rfl⟩⟩
  have t := firstAfter_mem a
  have q : w h∉Sums (C:Set G) h :=
    p.2.2.2.2 _ (window_iff.mp a.2.2) a.1 a.2.1
  refine (option_iff a).mpr ⟨⟨c _ t.1 (u.pad (seed_first p.2.1 s) t.2),q⟩,?_⟩
  intro y v
  have b := Gen.add u (Gen.sums (seed_first p.2.1) v)
  rw [Nat.add_sub_of_le t.2] at b
  exact c _ t.1 b

theorem search_spec (s : 0∈C) (l : (Y:Set Nat)⊆upto n)
    {check : (Nat → Finset G) → Bool} {P : (Nat → Set G) → Prop}
    (test : ∀ v : Nat → G, 1∈Y → (check (seeds C Y v) = true ↔ P (Seed C Y v)))
    (necessary : ∀ v∈Picks C Y n, P (Seed C Y v) →
      Clean C Y (Rows 0 (Seed C Y v) ∅)) :
    search C n Y check = true ↔ ∃ v∈Picks C Y n, P (Seed C Y v) := by
  rw [search,Bool.and_eq_true,decide_eq_true_eq,visit_iff]
  constructor
  · rintro ⟨g,v,u,t,b⟩
    exact ⟨_,chosen s l g u t,(test v g.2).mp b⟩
  rintro ⟨w,p,c⟩
  let v i := if Active Y i then w i else (0:G)
  have b := necessary w p c
  refine ⟨⟨p.1,p.2.1⟩,v,?_,?_,(test v p.2.1).mpr ?_⟩
  · intro i _ _
    unfold v
    by_cases a : Active Y i
    · rw [ite_eq_left a]
      exact required_option s p b a
    rw [ite_eq_right a]
    exact (option_off a).mpr rfl
  · intro i q
    exact ite_eq_right (fun a => by have := a.1; have := a.bound l; omega)
  have g : Seed C Y v = Seed C Y w := by
    funext i
    ext x
    by_cases a : Active Y i
    · simp only [Seed,Requests,v,ite_eq_left a]
    have z : ∀ u : Nat → G, x∈Seed C Y u i ↔ Below Y i ∧ (i=1 ∧ x∈C) := by
      intro u
      exact ⟨fun t => ⟨t.1,t.2.resolve_right fun h => a ⟨h.1,h.2.1,window_iff.mpr t.1⟩⟩,
        fun t => ⟨t.1,.inl t.2⟩⟩
    exact (z v).trans (z w).symm
  rwa [g]

#print axioms visit_iff
#print axioms search_spec
end AbelianSpectra.Scalar.Run
