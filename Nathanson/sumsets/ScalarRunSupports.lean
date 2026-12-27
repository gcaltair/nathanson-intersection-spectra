import ScalarRunChoices

/-!
# Constructing the antichain of essential scalar supports

The search starts at the forced degree-one image. A new request h,x only
requires the elements of one representation of e • x by h terms. Branches
stop as soon as the residual target is represented by the current support.
Dominated supports can be discarded immediately, even before processing
the remaining requests. No powerset of the ambient image is constructed.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar.Run
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G]
  {C D E B : Finset G} {A : Set G} {U : Nat → Finset G} {Y : Finset Nat}
  {S : Finset (Finset G)} {w : Nat → G} {e n h : Nat} {x : G}

/-- Enlarge D by the letters of a representation of x. Once there
is just one letter left, it must equal the residual target. -/
def pieces (E : Finset G) : Nat → Finset G → G → Finset (Finset G)
  | 0, D, x => if x=0 then {D} else ∅
  | k+1, D, x =>
    if x∈sums D (k+1) then {D}
    else if k=0 then
      if x∈E then {insert x D} else ∅
    else E.biUnion fun a => pieces E k (insert a D) (x-a)

theorem pieces_sound (s : D⊆E) (r : B∈pieces E h D x) :
    D⊆B ∧ B⊆E ∧ x∈Sums (B:Set G) h := by
  induction h generalizing x D with
  | zero =>
    rw [pieces] at r
    split at r
    next t =>
      obtain rfl := Finset.mem_singleton.mp r
      exact ⟨Finset.Subset.refl _,s,sum_zero.mpr t⟩
    exact (Finset.notMem_empty _ r).elim
  | succ k ih =>
    rw [pieces] at r
    split at r
    next t =>
      obtain rfl := Finset.mem_singleton.mp r
      exact ⟨Finset.Subset.refl _,s,mem_sums.mp t⟩
    split at r
    next t =>
      subst k
      split at r
      next m =>
        obtain rfl := Finset.mem_singleton.mp r
        exact ⟨Finset.subset_insert _ _,Finset.insert_subset_iff.mpr ⟨m,s⟩,
          sum_one.mpr (Finset.mem_insert_self _ _)⟩
      exact (Finset.notMem_empty _ r).elim
    obtain ⟨a,m,r⟩ := Finset.mem_biUnion.mp r
    obtain ⟨q,b,u⟩ := ih (Finset.insert_subset_iff.mpr ⟨m,s⟩) r
    obtain ⟨q',i⟩ := Finset.insert_subset_iff.mp q
    exact ⟨i,b,sum_succ.mpr ⟨a,q',_,u,add_sub_cancel _ _⟩⟩

theorem pieces_refine (a : A⊆(E:Set G)) (d : (D:Set G)⊆A)
    (t : x∈Sums A h) : ∃ B∈pieces E h D x, (B:Set G)⊆A := by
  induction h generalizing x D with
  | zero =>
    rw [pieces,ite_eq_left (sum_zero.mp t)]
    exact ⟨_,Finset.mem_singleton_self _,d⟩
  | succ k ih =>
    rw [pieces]
    split
    · exact ⟨_,Finset.mem_singleton_self _,d⟩
    split
    next eq =>
      subst k
      have u := sum_one.mp t
      rw [ite_eq_left (show x∈E from a u)]
      exact ⟨_,Finset.mem_singleton_self _,by rw [Finset.coe_insert]; exact Set.insert_subset u d⟩
    obtain ⟨y,m,z,q,rfl⟩ := sum_succ.mp t
    have g : (↑(insert y D):Set G)⊆A := by
      rw [Finset.coe_insert]
      exact Set.insert_subset m d
    obtain ⟨B,b,l⟩ := ih g q
    exact ⟨_,Finset.mem_biUnion.mpr ⟨y,a m,by rwa [add_sub_cancel_left]⟩,l⟩

def prune (S : Finset (Finset G)) :=
  S.filter fun B => ∀ D∈S, D⊆B → B⊆D

omit [AddCommGroup G] in
theorem prune_refine (u : D∈S) : ∃ B∈prune S, B⊆D := by
  let F := S.filter (fun B => B⊆D)
  have v : D∈F := Finset.mem_filter.mpr ⟨u,Finset.Subset.refl _⟩
  obtain ⟨B,t⟩ := Finset.exists_minimalFor id F ⟨D,v⟩
  obtain ⟨g,i⟩ := Finset.mem_filter.mp t.1
  refine ⟨B,Finset.mem_filter.mpr ⟨g,?_⟩,i⟩
  intro L a b
  exact t.2 (Finset.mem_filter.mpr ⟨a,Finset.Subset.trans b i⟩) b

/-- Above degree one a seed row has at most one element. -/
def Sparse (U : Nat → Finset G) : Prop :=
  ∀ h, 1<h → ∀ x∈U h, ∀ y∈U h, x=y

omit [AddCommGroup G] [DecidableEq G] in
theorem sparse_seeds : Sparse (seeds C Y w) := by
  intro h p
  rw [seeds,ite_eq_right (show h≠1 by omega)]
  split <;> simp

/-- Constraints through degree n, including the entire degree-one
requirement even at n=0. This convention simplifies initialization. -/
def Good (E : Finset G) (e : Nat) (U : Nat → Finset G) (n : Nat) (A : Set G) :=
  A⊆(E:Set G) ∧ (∀ x∈U 1, e • x∈A) ∧
    ∀ h, 1<h → h≤n → ∀ x∈U h, e • x∈Sums A h

def grow (E : Finset G) (e : Nat) (U : Nat → Finset G) (h : Nat) (D : Finset G) :=
  if 1<h ∧ (U h).Nonempty then
    (U h).biUnion fun x => pieces E h D (e • x)
  else {D}

theorem grow_sound (p : Sparse U) (d : Good E e U n D)
    (r : B∈grow E e U (n+1) D) : Good E e U (n+1) B := by
  rw [grow] at r
  split at r
  next g =>
    obtain ⟨x,m,u⟩ := Finset.mem_biUnion.mp r
    obtain ⟨a,b,l⟩ := pieces_sound (Finset.coe_subset.mp d.1) u
    refine ⟨Finset.coe_subset.mpr b,fun z q => a (d.2.1 z q),?_⟩
    intro h k i y t
    rcases Nat.eq_or_lt_of_le i with rfl|i
    · rwa [p _ k y t x m]
    exact sum_mono (d.2.2 _ k (by omega) y t) (Finset.coe_subset.mpr a)
  next g =>
    obtain rfl := Finset.mem_singleton.mp r
    refine ⟨d.1,d.2.1,?_⟩
    intro h k i y t
    rcases Nat.eq_or_lt_of_le i with rfl|i
    · exact (g ⟨k,y,t⟩).elim
    exact d.2.2 _ k (by omega) y t

theorem grow_refine (a : Good E e U (n+1) A) (d : (D:Set G)⊆A) :
    ∃ B∈grow E e U (n+1) D, (B:Set G)⊆A := by
  rw [grow]
  split
  next g =>
    obtain ⟨x,m⟩ := g.2
    obtain ⟨B,u,i⟩ := pieces_refine a.1 d (a.2.2 _ g.1 le_rfl x m)
    exact ⟨B,Finset.mem_biUnion.mpr ⟨_,m,u⟩,i⟩
  exact ⟨_,Finset.mem_singleton_self _,d⟩

def pool (E : Finset G) (e : Nat) (U : Nat → Finset G) : Nat → Finset (Finset G)
  | 0 => {(U 1).image (fun x => e • x)}
  | n+1 => prune ((pool E e U n).biUnion (grow E e U (n+1)))

theorem pool_sound (q : (E:Set G)=multiples G e) (p : Sparse U)
    (r : D∈pool E e U n) : Good E e U n D := by
  induction n generalizing D with
  | zero =>
    rw [pool] at r
    obtain rfl := Finset.mem_singleton.mp r
    refine ⟨?_,fun x m => Finset.mem_image.mpr ⟨x,m,rfl⟩,fun h a b => False.elim (by omega)⟩
    rw [q]
    intro y t
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp t
    exact ⟨x,rfl⟩
  | succ n ih =>
    rw [pool] at r
    obtain ⟨B,b,u⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp r).1
    exact grow_sound p (ih b) u

theorem pool_refine (a : Good E e U n A) :
    ∃ B∈pool E e U n, (B:Set G)⊆A := by
  induction n with
  | zero =>
    rw [pool]
    refine ⟨_,Finset.mem_singleton_self _,?_⟩
    intro y t
    obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp t
    exact a.2.1 _ m
  | succ n ih =>
    obtain ⟨B,b,d⟩ := ih ⟨a.1,a.2.1,fun h i l => a.2.2 h i (by omega)⟩
    obtain ⟨D,u,s⟩ := grow_refine a d
    rw [pool]
    obtain ⟨L,v,t⟩ := prune_refine (Finset.mem_biUnion.mpr ⟨B,b,u⟩ :
      D∈(pool E e U n).biUnion (grow E e U (n+1)))
    exact ⟨L,v,Set.Subset.trans (Finset.coe_subset.mpr t) s⟩

theorem pool_irredundant (u : D∈pool E e U n) (v : B∈pool E e U n)
    (i : B⊆D) : D⊆B := by
  cases n with
  | zero =>
    rw [pool] at u v
    rw [Finset.mem_singleton.mp u,Finset.mem_singleton.mp v]
  | succ n =>
    rw [pool] at u v
    exact (Finset.mem_filter.mp u).2 _ (Finset.mem_filter.mp v).1 i

omit [DecidableEq G] in
theorem good_fits (q : (E:Set G)=multiples G e) (o : 1∈Y) (l : (Y:Set Nat)⊆upto n) :
    Good E e (seeds C Y w) n A ↔ Fits e (Seed C Y w) A := by
  rw [bounded_fits l,←view_seeds o]
  constructor
  · intro t
    refine ⟨by rw [←q]; exact t.1,?_⟩
    intro h i x a
    rcases h with _|(_|k)
    · have g : x∈seeds C Y w 0 := a
      simp [seeds,Active] at g
    · exact sum_one.mpr (t.2.1 x a)
    exact t.2.2 _ (by omega) i _ a
  intro t
  exact ⟨by rw [q]; exact t.1,fun x a => sum_one.mp (t.2 1 (l o) x a),fun h _ => t.2 h⟩

theorem pool_fits (q : (E:Set G)=multiples G e) (o : 1∈Y) (l : (Y:Set Nat)⊆upto n)
    (u : D∈pool E e (seeds C Y w) n) : Fits e (Seed C Y w) D :=
  (good_fits q o l).mp (pool_sound q sparse_seeds u)

theorem fits_refine (q : (E:Set G)=multiples G e) (o : 1∈Y) (l : (Y:Set Nat)⊆upto n)
    (t : Fits e (Seed C Y w) A) :
    ∃ B∈pool E e (seeds C Y w) n, (B:Set G)⊆A :=
  pool_refine ((good_fits q o l).mpr t)

/-- The computed supports are exactly all inclusion-minimal feasible
sets. No infinitude or minimality assumption on the modulus is used. -/
theorem pool_exact (q : (E:Set G)=multiples G e) (o : 1∈Y) (l : (Y:Set Nat)⊆upto n) :
    (∃ D∈pool E e (seeds C Y w) n, (D:Set G)=A) ↔ A∈MinimalFits e (Seed C Y w) := by
  constructor
  · rintro ⟨D,u,rfl⟩
    refine ⟨pool_fits q o l u,?_⟩
    intro F t a
    obtain ⟨B,v,b⟩ := fits_refine q o l t
    have i := pool_irredundant u v (Finset.coe_subset.mp (Set.Subset.trans b a))
    exact Set.Subset.trans (Finset.coe_subset.mpr i) b
  intro t
  obtain ⟨D,u,d⟩ := fits_refine q o l t.1
  exact ⟨D,u,Set.Subset.antisymm d (t.2 _ (pool_fits q o l u) d)⟩

#print axioms pool_exact
#print axioms pieces_sound
#print axioms pieces_refine
#print axioms pool_sound
#print axioms pool_refine
end AbelianSpectra.Scalar.Run
