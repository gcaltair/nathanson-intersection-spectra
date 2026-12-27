import SemigroupSpectra

/-!
# Index sets for general product intersection sets

Nathanson, arXiv:2604.04781v3, Problem 2. Section 1 allows arbitrary
subsets and requires infinitely many distinct ones. A family need not be
monotone. The type of indices is assumed infinite for the main theorem.

Main declarations: `problem_two`, `large_index`, `countable_core`,
`Threshold.cardinal_threshold`.
The latter theorem supplies a commutative semigroup for each infinite
index threshold, with associativity and commutativity proved in Lean.
Use the companion SemigroupSpectra.lean, built first, as the only import.
-/

set_option autoImplicit false
namespace ProductIntersections
namespace General
universe u v w
section

variable {S : Type u} {Q : Type v} {R : Type w} {C B : Family S}
  {A : Q → Family S} {op : Law S} {X : Nat → Prop}

def InfiniteType (Q : Type v) : Prop := Unbounded (fun _ : Q => True)

theorem inject_nat (i : Unbounded B) :
    ∃ e : Nat → S, Function.Injective e ∧ ∀ n, B (e n) := by
  let P := fun (_ : Nat) F => [(i F).choose]
  let U := build P
  let e := fun n => (i (U n)).choose
  have sep : ∀ n k, n < k → e n ≠ e k := by
    intro n k nk r
    have m : e k ∈ seen (fun j => P j (build P j)) k := by
      apply in_seen nk
      rw [← r]
      exact List.mem_singleton.mpr rfl
    rw [← build_eq] at m
    exact (i (U k)).choose_spec.2 m
  refine ⟨e,?_,fun n => (i (U n)).choose_spec.1⟩
  intro n k r
  have : ¬ n < k := fun p => sep n k p r
  have : ¬ k < n := fun p => sep k n p r.symm
  omega

theorem infinite_range {f : Nat → S} (i : Function.Injective f) :
    Unbounded (fun z => ∃ n, z = f n) := by
  intro F
  have : ∃ q, ∀ n, q ≤ n → f n ∉ F := by
    induction F with
    | nil => exact ⟨0,by simp⟩
    | cons z F ih =>
      obtain ⟨q,e⟩ := ih
      by_cases a : ∃ k, z = f k
      · obtain ⟨k,rfl⟩ := a
        refine ⟨q+k+1,fun n t m => ?_⟩
        rcases List.mem_cons.mp m with r | r
        · have := i r
          omega
        · exact e n (by omega) r
      · exact ⟨q,fun n t m => (List.mem_cons.mp m).elim
          (fun r => a ⟨n,r.symm⟩) (e n t)⟩
  obtain ⟨q,e⟩ := this
  exact ⟨f q,⟨q,rfl⟩,e q (Nat.le_refl _)⟩

theorem split_index (i : InfiniteType Q) : ∃ f : Q → Sum Q Nat, Function.Surjective f := by
  classical
  obtain ⟨e,inj,_⟩ := inject_nat i
  let f := fun q =>
    if h : ∃ n, q = e n then
      if h.choose % 2 = 0 then Sum.inl (e (h.choose / 2)) else Sum.inr (h.choose / 2)
    else Sum.inl q
  have r : ∀ n, f (e n) =
      if n % 2 = 0 then Sum.inl (e (n/2)) else Sum.inr (n/2) := by
    intro n
    have h : ∃ k, e n = e k := ⟨n,rfl⟩
    unfold f
    rw [dite_eq_left h, ← inj h.choose_spec]
  refine ⟨f,?_⟩
  rintro (q | n)
  · by_cases h : ∃ n, q = e n
    · obtain ⟨k,rfl⟩ := h
      refine ⟨e (2*k),?_⟩
      rw [r,ite_eq_left (by omega),show 2*k/2=k by omega]
    · refine ⟨q,?_⟩
      unfold f
      rw [dite_eq_right h]
  · refine ⟨e (2*n+1),?_⟩
    rw [r,ite_eq_right (by omega),show (2*n+1)/2=n by omega]

def Varies (A : Q → Family S) : Prop := Unbounded (fun D => ∃ q, D = A q)

structure Realizes (op : Law S) (C : Family S) (X : Nat → Prop) (A : Q → Family S) :
    Prop where
  core : ∀ z, C z ↔ ∀ q, A q z
  orders : ∀ h, X h ↔ 0 < h ∧ ∀ x, Word op C h x ↔ ∀ q, Word op (A q) h x

def InFamily (Q : Type v) (m : SemigroupOn S) (C : Family S) (X : Nat → Prop) : Prop :=
  ∃ A : Q → Family S, Varies A ∧ Realizes m.op C X A

/-- There must be infinitely many available outsiders. -/
theorem complement_infinite (v : Varies A) (r : Realizes op C X A) :
    Unbounded (fun z => ¬ C z) := by
  intro F
  have list : ∃ L : List (Family S), ∀ P : Family S,
      (∀ z, P z → z ∈ F) → P ∈ L := by
    induction F with
    | nil =>
      refine ⟨[fun _ => False],fun P s => List.mem_singleton.mpr ?_⟩
      funext z
      exact propext ⟨fun b => List.not_mem_nil (s z b),fun b => False.elim b⟩
    | cons a F ih =>
      obtain ⟨L,l⟩ := ih
      refine ⟨L ++ L.map (fun P z => z = a ∨ P z),?_⟩
      intro P s
      by_cases p : P a
      · apply List.mem_append_right
        apply List.mem_map.mpr
        refine ⟨fun z => P z ∧ z ≠ a, l _ ?_, ?_⟩
        · exact fun z h => (List.mem_cons.mp (s z h.1)).resolve_left h.2
        · funext z
          apply propext
          constructor
          · rintro (rfl | h)
            · exact p
            · exact h.1
          · intro h
            exact (Classical.em (z=a)).imp_right fun n => ⟨h,n⟩
      · exact List.mem_append_left _ (l _ fun z h =>
          (List.mem_cons.mp (s z h)).resolve_left (fun e => p (e ▸ h)))
  obtain ⟨L,l⟩ := list
  obtain ⟨_,⟨q,rfl⟩,a⟩ := v (L.map (fun P z => ¬ P z))
  apply Classical.byContradiction
  intro no
  apply a
  apply List.mem_map.mpr
  refine ⟨fun z => ¬ A q z,l _ ?_,?_⟩
  · exact fun z p => Classical.byContradiction fun f =>
      no ⟨z,fun c => p ((r.core z).mp c q),f⟩
  · funext z
    exact propext ⟨Classical.byContradiction,fun t u => u t⟩

end

section

variable {S : Type u} {Q : Type v} {R : Type w} {C B : Family S}
  {A : Q → Family S} {op : Law S} {X : Nat → Prop} {m : SemigroupOn S}

theorem Realizes.pull (r : Realizes op C X A) (f : R → Q) (s : Function.Surjective f) :
    Realizes op C X (fun i => A (f i)) := by
  have t : ∀ P : Q → Prop, (∀ q, P q) ↔ ∀ i, P (f i) := by
    intro P
    refine ⟨fun a i => a (f i),?_⟩
    intro a q
    obtain ⟨i,rfl⟩ := s q
    exact a i
  refine ⟨fun z => (r.core z).trans (t (fun q => A q z)),?_⟩
  intro h
  rw [r.orders]
  exact ⟨fun ⟨p,u⟩ => ⟨p,fun x => (u x).trans (t (fun q => Word op (A q) h x))⟩,
    fun ⟨p,u⟩ => ⟨p,fun x => (u x).trans (t (fun q => Word op (A q) h x)).symm⟩⟩

theorem Varies.pull (v : Varies A) (f : R → Q) (s : Function.Surjective f) :
    Varies (fun i => A (f i)) := by
  intro F
  obtain ⟨_,⟨q,rfl⟩,n⟩ := v F
  obtain ⟨i,rfl⟩ := s q
  exact ⟨_,⟨i,rfl⟩,n⟩

theorem Realizes.extend (r : Realizes op C X A) (i : InfiniteType Q)
    (b : Unbounded (fun z => ¬ C z)) : ∃ T : Q → Family S, Varies T ∧ Realizes op C X T := by
  obtain ⟨e,j,o⟩ := inject_nat b
  let E := fun n z => z ≠ e n
  let T : Sum Q Nat → Family S := Sum.elim A E
  have v : Varies T := by
    have unique : Function.Injective E := by
      intro n k p
      apply j
      apply Classical.byContradiction
      intro g
      have h : E k (e n) := g
      rw [← p] at h
      exact h rfl
    intro F
    obtain ⟨_,⟨n,rfl⟩,f⟩ := infinite_range unique F
    exact ⟨_,⟨.inr n,rfl⟩,f⟩
  have extra : ∀ n, ∃ q, ∀ z, A q z → E n z := by
    intro n
    have : ∃ q, ¬ A q (e n) := by
      apply Classical.byContradiction
      intro a
      exact o n ((r.core _).mpr fun q => Classical.byContradiction fun h => a ⟨q,h⟩)
    obtain ⟨q,p⟩ := this
    exact ⟨q,fun z g u => p (u ▸ g)⟩
  have allT : ∀ (P : Family S → Prop), (∀ U V, P U → (∀ z, U z → V z) → P V) →
      ((∀ q, P (A q)) ↔ ∀ t, P (T t)) := by
    intro P g
    refine ⟨?_,fun u q => u (.inl q)⟩
    rintro u (q | n)
    · exact u q
    · obtain ⟨q,p⟩ := extra n
      exact g _ _ (u q) p
  have rt : Realizes op C X T := by
    refine ⟨fun z => (r.core z).trans (allT (fun U => U z) (fun _ _ a y => y z a)),?_⟩
    intro h
    have eq : ∀ x, (∀ q, Word op (A q) h x) ↔ ∀ t, Word op (T t) h x :=
      fun x => allT (fun U => Word op U h x) (fun _ _ w d => w.mono d)
    rw [r.orders]
    exact ⟨fun ⟨p,u⟩ => ⟨p,fun x => (u x).trans (eq x)⟩,
      fun ⟨p,u⟩ => ⟨p,fun x => (u x).trans (eq x).symm⟩⟩
  obtain ⟨f,s⟩ := split_index i
  exact ⟨_,v.pull f s,rt.pull f s⟩

theorem Realizes.bad (r : Realizes op C X A) {h : Nat} (o : Omitted X h) :
    ∃ x, ¬ Word op C h x ∧ ∀ q, Word op (A q) h x := by
  apply Classical.byContradiction
  intro g
  apply o.2
  apply (r.orders h).mpr
  refine ⟨o.1,fun x => ⟨fun w q => w.mono fun z p => (r.core z).mp p q,?_⟩⟩
  exact fun u => Classical.byContradiction fun n => g ⟨x,n,u⟩

theorem Realizes.avoid (r : Realizes op C X A) {h : Nat} {x : S}
    (p : X h) (u : ¬ Word op C h x) : ∃ q, ¬ Word op (A q) h x := by
  apply Classical.byContradiction
  intro n
  apply u
  apply (((r.orders h).mp p).2 x).mpr
  exact fun q => Classical.byContradiction fun f => n ⟨q,f⟩

end

section

variable {S : Type u} {Q : Type v} {R : Type w} {C B : Family S}
  {A : Q → Family S} {op : Law S} {X : Nat → Prop} {m : SemigroupOn S}

/-! ## A coloring criterion
For each unsuccessful order h fix one target w h outside the core power.
A selection picks just one representation of each such target.
For each successful order k and each outside product x there is a vertex
(k,x). A set of vertices is independent when one selection avoids all the
products indexed by those vertices. -/

def Targets (op : Law S) (C : Family S) (X : Nat → Prop) (w : Nat → S) : Prop :=
  ∀ h, Omitted X h → ¬ Word op C h (w h)

def Vertex (op : Law S) (C : Family S) (X : Nat → Prop) (h : Nat) (x : S) : Prop :=
  X h ∧ ¬ Word op C h x

def Selects (op : Law S) (X : Nat → Prop) (w : Nat → S) (L : Nat → List S) : Prop :=
  ∀ h, Omitted X h → (L h).length = h ∧ Value op (L h) (w h)

def Pool (C : Family S) (X : Nat → Prop) (L : Nat → List S) : Family S :=
  fun z => C z ∨ ∃ h, Omitted X h ∧ z ∈ L h

def Independent (op : Law S) (C : Family S) (X : Nat → Prop) (w : Nat → S)
    (T : Nat → S → Prop) : Prop :=
  ∃ L, Selects op X w L ∧
    ∀ h x, Vertex op C X h x → T h x → ¬ Word op (Pool C X L) h x

def Colorable (Q : Type v) (op : Law S) (C : Family S) (X : Nat → Prop) : Prop :=
  ∃ w, Targets op C X w ∧ ∃ color : Nat → S → Q, ∀ q,
    Independent op C X w (fun h x => color h x = q)

variable {w : Nat → S} {h : Nat} {x : S} {L : Nat → List S}

theorem Selects.cover (s : Selects op X w L) (o : Omitted X h) :
    Word op (Pool C X L) h (w h) :=
  ⟨L h,(s h o).1,(s h o).2,fun _ p => .inr ⟨h,o,p⟩⟩

theorem select_inside (p : ∀ z, C z → B z)
    (g : ∀ h, Omitted X h → Word op B h (w h)) :
    ∃ L, Selects op X w L ∧ ∀ z, Pool C X L z → B z := by
  have pick : ∀ h, ∃ R : List S, Omitted X h →
      R.length = h ∧ Value op R (w h) ∧ ∀ z ∈ R, B z := by
    intro h
    by_cases o : Omitted X h
    · obtain ⟨R,r⟩ := g h o
      exact ⟨R,fun _ => r⟩
    · exact ⟨[],fun u => False.elim (o u)⟩
  refine ⟨fun h => (pick h).choose,
    fun h o => ⟨((pick h).choose_spec o).1, ((pick h).choose_spec o).2.1⟩,?_⟩
  rintro z (c | ⟨h,o,l⟩)
  · exact p z c
  · exact ((pick h).choose_spec o).2.2 z l

theorem InFamily.colors (a : InFamily Q m C X) (i : InfiniteType Q) :
    Colorable Q m.op C X := by
  obtain ⟨A,v,r⟩ := a
  obtain ⟨z,_,_⟩ := complement_infinite v r []
  obtain ⟨q₀,_,_⟩ := i []
  obtain ⟨w,b⟩ := labels X z _ (fun _ o => r.bad o)
  have mark : ∀ h x, ∃ q, Vertex m.op C X h x → ¬ Word m.op (A q) h x := by
    intro h x
    by_cases t : Vertex m.op C X h x
    · obtain ⟨q,d⟩ := r.avoid t.1 t.2
      exact ⟨q,fun _ => d⟩
    · exact ⟨q₀,fun u => False.elim (t u)⟩
  refine ⟨w,fun h o => (b h o).1,fun h x => (mark h x).choose,?_⟩
  intro q
  obtain ⟨L,s,d⟩ := select_inside (fun z c => (r.core z).mp c q)
    (fun h o => (b h o).2 q)
  refine ⟨L,s,?_⟩
  rintro h x t rfl u
  exact (mark h x).choose_spec t (u.mono d)

theorem Colorable.realizes (a : Colorable Q op C X)
    (zero : ¬ X 0) (one : X 1) : ∃ A : Q → Family S, Realizes op C X A := by
  obtain ⟨w,b,f,r⟩ := a
  let L := fun q => (r q).choose
  let A := fun q => Pool C X (L q)
  have exacts : ∀ h, X h ↔ 0 < h ∧ ∀ x, Word op C h x ↔ ∀ q, Word op (A q) h x := by
    intro h
    constructor
    · intro good
      have pos : 0 < h := by
        by_cases h0 : h = 0
        · subst h
          exact False.elim (zero good)
        · omega
      refine ⟨pos, fun x => ⟨fun u _ => u.mono fun _ t => .inl t,?_⟩⟩
      intro u
      apply Classical.byContradiction
      intro bad
      exact (r (f h x)).choose_spec.2 h x ⟨good,bad⟩ rfl (u (f h x))
    · rintro ⟨pos,g⟩
      apply Classical.byContradiction
      intro t
      have o : Omitted X h := ⟨pos,t⟩
      exact b h o ((g _).mpr (fun q => (r q).choose_spec.1.cover o))
  refine ⟨A,?_,exacts⟩
  intro z
  refine ⟨fun p _ => .inl p,?_⟩
  intro u
  exact Word.one.mp ((((exacts 1).mp one).2 z).mpr fun q => Word.one.mpr (u q))

/-- Problem 2, with Q an arbitrary infinite index type. This condition uses
only the colorability of a hypergraph built from products and word choices. -/
theorem problem_two (m : SemigroupOn S) (C : Family S) (X : Nat → Prop)
    (i : InfiniteType Q) :
    InFamily Q m C X ↔
      Unbounded (fun z => ¬ C z) ∧ ¬ X 0 ∧ X 1 ∧ Colorable Q m.op C X := by
  constructor
  · intro a
    have color := a.colors i
    obtain ⟨A,v,r⟩ := a
    refine ⟨complement_infinite v r,fun u => Nat.lt_irrefl 0 (((r.orders 0).mp u).1),
      (r.orders 1).mpr ⟨by omega,?_⟩,color⟩
    intro z
    exact ⟨fun u q => Word.one.mpr ((r.core z).mp (Word.one.mp u) q),
      fun u => Word.one.mpr ((r.core z).mpr fun q => Word.one.mp (u q))⟩
  · rintro ⟨b,z,o,c⟩
    obtain ⟨A,r⟩ := c.realizes z o
    exact r.extend i b

end

section

variable {S : Type u} {Q : Type v} {R : Type w} {C B : Family S}
  {A : Q → Family S} {op : Law S} {X : Nat → Prop} {m : SemigroupOn S}

/-- Enough indices to code finite words over the core together with
countably many extra letters. -/
def Room (Q : Type v) (C : Family S) : Prop :=
  ∃ f : List (Sum {z // C z} Nat) → Q, Function.Injective f

def listCode {U : Type w} (g : U → Nat) : List U → Nat
  | [] => 0
  | a::L => code (g a) (listCode g L) + 1

theorem listCode_inj {U : Type w} {g : U → Nat} (inj : Function.Injective g) :
    Function.Injective (listCode g) := by
  intro L M
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => exact fun _ => rfl
    | cons a M => simp [listCode]
  | cons a L ih =>
    cases M with
    | nil => simp [listCode]
    | cons b M =>
      intro e
      rw [listCode,listCode] at e
      obtain ⟨f,q⟩ := code_inj (Nat.succ.inj e)
      rw [inj f,ih q]

theorem slot_codes (L : Nat → List S) :
    ∃ f : S → Nat, ∀ z, (∃ k, z ∈ L k) → Slot L (f z) z := by
  have pick : ∀ z, ∃ n, (∃ k, z ∈ L k) → Slot L n z := by
    intro z
    by_cases p : ∃ k, z ∈ L k
    · obtain ⟨k,m⟩ := p
      obtain ⟨j,t⟩ := List.mem_iff_getElem?.mp m
      exact ⟨code k j,fun _ => ⟨k,j,rfl,t⟩⟩
    · exact ⟨0,fun e => False.elim (p e)⟩
  exact ⟨fun z => (pick z).choose,fun z => (pick z).choose_spec⟩

theorem countable_room (small : Covered C) (i : InfiniteType Q) : Room Q C := by
  obtain ⟨L,p⟩ := small
  obtain ⟨f,r⟩ := slot_codes L
  let g : Sum {z // C z} Nat → Nat := Sum.elim (fun z => 2*f z.1) (fun n => 2*n+1)
  have j : Function.Injective g := by
    rintro (a|a) (b|b) e
    · change 2*f a.1 = 2*f b.1 at e
      have t : f a.1 = f b.1 := by omega
      have h := r a.1 (p _ a.2)
      rw [t] at h
      exact congrArg Sum.inl (Subtype.ext (h.unique (r b.1 (p _ b.2))))
    · change 2*f a.1 = 2*b+1 at e
      omega
    · change 2*a+1 = 2*f b.1 at e
      omega
    · change 2*a+1 = 2*b+1 at e
      rw [show a=b by omega]
  obtain ⟨e,t,_⟩ := inject_nat i
  exact ⟨fun L => e (listCode g L),fun _ _ h => listCode_inj j (t h)⟩

theorem encode_pool (C : Family S) (X : Nat → Prop) (L : Nat → List S) :
    ∃ f : S → Sum {z // C z} Nat,
      ∀ z y, Pool C X L z → Pool C X L y → f z = f y → z = y := by
  classical
  obtain ⟨g,r⟩ := slot_codes L
  let f := fun z => if h : C z then Sum.inl (⟨z,h⟩ : {z // C z}) else Sum.inr (g z)
  refine ⟨f,?_⟩
  intro z y p q e
  unfold f at e
  by_cases a : C z
  · rw [dite_eq_left a] at e
    by_cases b : C y
    · rw [dite_eq_left b] at e
      exact congrArg Subtype.val (Sum.inl.inj e)
    · rw [dite_eq_right b] at e
      contradiction
  · rw [dite_eq_right a] at e
    by_cases b : C y
    · rw [dite_eq_left b] at e
      contradiction
    · rw [dite_eq_right b] at e
      obtain ⟨k,_,u⟩ := p.resolve_left a
      obtain ⟨j,_,v⟩ := q.resolve_left b
      have s := r z ⟨k,u⟩
      rw [Sum.inr.inj e] at s
      exact s.unique (r y ⟨j,v⟩)

theorem map_inj {U : Type w} {f : S → U}
    (inj : ∀ z y, B z → B y → f z = f y → z = y) {L M : List S}
    (u : ∀ z ∈ L, B z) (v : ∀ z ∈ M, B z) (e : L.map f = M.map f) :
    L = M := by
  induction L generalizing M with
  | nil =>
    cases M <;> simp_all
  | cons a L ih =>
    cases M with
    | nil => simp at e
    | cons b M =>
      rw [List.map_cons,List.map_cons] at e
      obtain ⟨r,s⟩ := List.cons.inj e
      have t := inj a b (u a (by simp)) (v b (by simp)) r
      have k := ih (fun z m => u z (List.mem_cons_of_mem _ m))
        (fun z m => v z (List.mem_cons_of_mem _ m)) s
      rw [t,k]

end

section

variable {S : Type u} {Q : Type v} {R : Type w} {C B : Family S}
  {A : Q → Family S} {op : Law S} {X : Nat → Prop} {m : SemigroupOn S}

theorem value_unique {x y : S} {L : List S} (u : Value op L x) (v : Value op L y) :
    x = y := by
  obtain ⟨a,R,rfl,rfl⟩ := u
  obtain ⟨b,T,e,rfl⟩ := v
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  rfl

/-- Give every pair represented in one pool a private color. All other
pairs can share one further color, because this pool avoids them all. -/
theorem private_colors (r : Room Q C) (L : Nat → List S) (X : Nat → Prop)
    (op : Law S) :
    ∃ f : Nat → S → Q, ∀ h x j y, Word op (Pool C X L) h x →
      f h x = f j y → h = j ∧ x = y := by
  obtain ⟨u,i⟩ := r
  obtain ⟨g,t⟩ := encode_pool C X L
  let B := Pool C X L
  have sel : ∀ h x, ∃ T : List S,
      (∀ z ∈ T, B z) ∧ (T ≠ [] → T.length = h ∧ Value op T x) ∧
        (Word op B h x → T ≠ []) := by
    intro h x
    by_cases w : Word op B h x
    · obtain ⟨T,l,v,d⟩ := w
      refine ⟨T,d,fun _ => ⟨l,v⟩,?_⟩
      obtain ⟨a,R,rfl,_⟩ := v
      simp
    · exact ⟨[],by simp,by simp,fun b => False.elim (w b)⟩
  let T := fun h x => (sel h x).choose
  refine ⟨fun h x => u ((T h x).map g),?_⟩
  intro h x j y w e
  have a := (sel h x).choose_spec
  have b := (sel j y).choose_spec
  have m : T h x = T j y := map_inj t a.1 b.1 (i e)
  have z : T h x ≠ [] := a.2.2 w
  have p : (T h x).length = h ∧ Value op (T h x) x := a.2.1 z
  rw [m] at p z
  have q := b.2.1 z
  exact ⟨p.1.symm.trans q.1,value_unique p.2 q.2⟩

/-- Each vertex can be avoided with a different selection. The targets w
are held fixed across all those selections. -/
def Separately (op : Law S) (C : Family S) (X : Nat → Prop) : Prop :=
  ∃ w, Targets op C X w ∧ ∀ h x, Vertex op C X h x →
    ∃ L, Selects op X w L ∧ ¬ Word op (Pool C X L) h x

theorem Colorable.separate (a : Colorable Q op C X) : Separately op C X := by
  obtain ⟨w,b,f,d⟩ := a
  refine ⟨w,b,?_⟩
  intro h x p
  obtain ⟨L,s,v⟩ := d (f h x)
  exact ⟨L,s,v h x p rfl⟩

theorem Separately.colors (a : Separately op C X) (r : Room Q C)
    (i : Unbounded (fun z => ¬ C z)) (one : X 1) : Colorable Q op C X := by
  obtain ⟨w,b,d⟩ := a
  obtain ⟨z,n,_⟩ := i []
  obtain ⟨L,s,_⟩ := d 1 z ⟨one,fun t => n (Word.one.mp t)⟩
  obtain ⟨f,t⟩ := private_colors r L X op
  refine ⟨w,b,f,?_⟩
  intro q
  by_cases a : ∃ h x, Vertex op C X h x ∧ Word op (Pool C X L) h x ∧ f h x = q
  · obtain ⟨h,x,p,y,rfl⟩ := a
    obtain ⟨U,m,v⟩ := d h x p
    refine ⟨U,m,?_⟩
    intro j z _ e
    obtain ⟨rfl,rfl⟩ := t h x j z y e.symm
    exact v
  · exact ⟨L,s,fun h x p e t => a ⟨h,x,p,t,e⟩⟩

theorem large_index (m : SemigroupOn S) (C : Family S) (X : Nat → Prop)
    (i : InfiniteType Q) (room : Room Q C) :
    InFamily Q m C X ↔
      Unbounded (fun z => ¬ C z) ∧ ¬ X 0 ∧ X 1 ∧ Separately m.op C X := by
  rw [problem_two m C X i]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d.separate⟩,
    fun ⟨a,b,c,d⟩ => ⟨a,b,c,d.colors room a c⟩⟩

/-- For a core covered by countably many finite sets there is no dependence
on the size of the infinite index type, even in an uncountable semigroup. -/
theorem countable_core (i : InfiniteType Q) (j : InfiniteType R) (small : Covered C) :
    InFamily Q m C X ↔ InFamily R m C X := by
  rw [large_index m C X i (countable_room small i),
      large_index m C X j (countable_room small j)]

end

namespace Threshold
section

/-! ## A sharp example for every infinite cardinal.
There are two generators aᵢ and dᵢ per index i. The only nonzero products
are aᵢ² = sᵢ, aᵢsᵢ = c, and aⱼdᵢ = pᵢ for j ≠ i, and their reversals.
Our fixed core consists of zero and the markers dᵢ. -/

inductive Elem (I : Type u)
  | zero
  | atom (i : I)
  | mark (i : I)
  | square (i : I)
  | pair (i : I)
  | cube

open Elem

variable {I : Type u} {Q : Type v}

open Classical in
noncomputable def mul : Law (Elem I)
  | atom i, atom j => if i = j then square i else zero
  | atom i, mark j => if i = j then zero else pair j
  | mark j, atom i => if i = j then zero else pair j
  | square i, atom j => if i = j then cube else zero
  | atom j, square i => if i = j then cube else zero
  | _, _ => zero

theorem comm (a b : Elem I) : mul a b = mul b a := by
  cases a <;> cases b <;> simp [mul]
  rename_i i j
  by_cases e : i = j
  · subst i
    simp
  · simp [e,Ne.symm e]

theorem zero_mul (z : Elem I) : mul zero z = zero := by cases z <;> rfl

theorem pair_mul (i : I) (z : Elem I) : mul (pair i) z = zero := by cases z <;> rfl

theorem cube_mul (z : Elem I) : mul cube z = zero := by cases z <;> rfl

theorem triple (a b c : Elem I) (u : mul (mul a b) c ≠ zero) :
    ∃ i, a = atom i ∧ b = atom i ∧ c = atom i ∧ mul (mul a b) c = cube := by
  cases a <;> cases b <;> simp [mul] at u
  all_goals rename_i i j
  all_goals by_cases e : i = j
  all_goals try {subst j; cases c <;> simp at u}
  all_goals try {have d := Ne.symm e; simp [e,d] at u}
  subst j
  cases c <;> simp at u
  rename_i k
  subst k
  exact ⟨i,rfl,rfl,rfl,by simp [mul]⟩

theorem triple_swap (a b c : Elem I) (u : mul (mul a b) c ≠ zero) :
    mul (mul a b) c = mul (mul c b) a := by
  obtain ⟨_,rfl,rfl,rfl,_⟩ := triple a b c u
  rfl

theorem assoc (a b c : Elem I) : mul (mul a b) c = mul a (mul b c) := by
  rw [comm a (mul b c),comm b c]
  by_cases u : mul (mul a b) c = zero
  · by_cases v : mul (mul c b) a = zero
    · exact u.trans v.symm
    · exact (triple_swap c b a v).symm
  · exact triple_swap a b c u

noncomputable def law (I : Type u) : SemigroupOn (Elem I) := ⟨mul,assoc⟩

def Core (I : Type u) : Family (Elem I) := fun z => z = zero ∨ ∃ i, z = mark i

def Stage (i : I) : Family (Elem I) := fun z => Core I z ∨ z = atom i

theorem base_zero : Core I zero := .inl rfl

theorem core_mul {a b : Elem I} (p : Core I a) (r : Core I b) : mul a b = zero := by
  rcases p with rfl | ⟨_,rfl⟩ <;> rcases r with rfl | ⟨_,rfl⟩ <;> rfl

theorem stage_mul {a b : Elem I} {i : I} (p : Stage i a) (r : Stage i b) :
    mul a b = zero ∨ mul a b = square i ∨ ∃ j, i ≠ j ∧ mul a b = pair j := by
  rcases p with p | rfl <;> rcases r with r | rfl
  · exact .inl (core_mul p r)
  · rcases p with rfl | ⟨j,rfl⟩
    · exact .inl rfl
    · by_cases e : i=j
      · exact .inl (by simp [mul,e])
      · exact .inr (.inr ⟨j,e,by simp [mul,e]⟩)
  · rcases r with rfl | ⟨j,rfl⟩
    · exact .inl rfl
    · by_cases e : i=j
      · exact .inl (by simp [mul,e])
      · exact .inr (.inr ⟨j,e,by simp [mul,e]⟩)
  · exact .inr (.inl (by simp [mul]))

end

section
open Elem
variable {I : Type u} {Q : Type v} {P : Family (Elem I)} {x : Elem I} {h : Nat}

theorem zero_fold (L : List (Elem I)) : L.foldl mul zero = zero := by
  induction L with
  | nil => rfl
  | cons z _ ih =>
    rw [List.foldl_cons,zero_mul]
    exact ih

theorem core_word (p : 0 < h) : Word mul (Core I) h zero := by
  induction h with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact Word.one.mpr base_zero
    | succ n => exact (ih (by omega)).snoc base_zero

theorem core_trivial (u : 2 ≤ h) (w : Word mul (Core I) h x) : x = zero := by
  obtain ⟨_,l,⟨a,L,rfl,rfl⟩,m⟩ := w
  cases L with
  | nil => simp at l; omega
  | cons b R =>
    have t := core_mul (m a (by simp)) (m b (by simp))
    rw [List.foldl_cons,t,zero_fold]

theorem long_trivial (u : 4 ≤ h) (w : Word mul P h x) : x = zero := by
  obtain ⟨_,l,⟨a,L,rfl,rfl⟩,_⟩ := w
  cases L with
  | nil => simp at l; omega
  | cons b R =>
    cases R with
    | nil => simp at l; omega
    | cons c T =>
      cases T with
      | nil => simp at l; omega
      | cons d U =>
        have t : mul (mul (mul a b) c) d = zero := by
          by_cases z : mul (mul a b) c = zero
          · rw [z,zero_mul]
          · obtain ⟨_,_,_,_,e⟩ := triple _ _ _ z
            rw [e,cube_mul]
        rw [List.foldl_cons,List.foldl_cons,List.foldl_cons,t,zero_fold]

theorem needs_atom (w : Word mul P 3 x) (u : x ≠ zero) : ∃ i, P (atom i) := by
  obtain ⟨_,l,⟨a,L,rfl,rfl⟩,m⟩ := w
  cases L with
  | nil => simp at l
  | cons b R =>
    cases R with
    | nil => simp at l
    | cons c T =>
      have : T = [] := by simpa using l
      subst T
      obtain ⟨i,rfl,_,_,_⟩ := triple a b c u
      exact ⟨i,m _ (by simp)⟩

theorem cube_word (i : I) : Word mul (Stage i) 3 cube := by
  refine ⟨[atom i,atom i,atom i],rfl,⟨_,_,rfl,?_⟩,?_⟩
  · simp [mul]
  · intro a p
    have : a = atom i := by simpa using p
    exact .inr this

theorem stage_square {i : I} (w : Word mul (Stage i) 2 x) :
    x = zero ∨ x = square i ∨ ∃ j, i ≠ j ∧ x = pair j := by
  obtain ⟨_,l,⟨a,L,rfl,rfl⟩,m⟩ := w
  cases L with
  | nil => simp at l
  | cons b R =>
    have : R = [] := by simpa using l
    subst R
    exact stage_mul (m a (by simp)) (m b (by simp))

theorem stage_common (i : InfiniteType I) (w : ∀ j, Word mul (Stage j) 2 x) : x = zero := by
  obtain ⟨a,_,_⟩ := i []
  rcases stage_square (w a) with e | rfl | ⟨b,_,rfl⟩
  · exact e
  · obtain ⟨b,_,n⟩ := i [a]
    rcases stage_square (w b) with g | g | ⟨_,_,g⟩
    · contradiction
    · exact False.elim (n (List.mem_singleton.mpr (Elem.square.inj g).symm))
    · contradiction
  · rcases stage_square (w b) with g | g | ⟨_,d,g⟩
    · contradiction
    · contradiction
    · exact False.elim (d (Elem.pair.inj g))

theorem atom_forced {i : I} (inc : ∀ z, Core I z → P z) (b : ¬ Word mul P 2 (pair i))
    {j : I} (p : P (atom j)) : j = i := by
  apply Classical.byContradiction
  intro d
  apply b
  have g : P (mark i) := inc _ (.inr ⟨i,rfl⟩)
  have t : Word mul P 2 (mul (atom j) (mark i)) :=
    (Word.one (op:=mul) |>.mpr p).snoc g
  simpa [mul,d] using t

end

section
open Elem
variable {I : Type u} {Q : Type v} {X : Nat → Prop}

def ExceptThree (h : Nat) := 0 < h ∧ h ≠ 3

theorem stage_core (i : InfiniteType I) : ∀ z, Core I z ↔ ∀ j, Stage j z := by
  refine fun z => ⟨fun c _ => .inl c,?_⟩
  intro u
  apply Classical.byContradiction
  intro p
  obtain ⟨a,_,_⟩ := i []
  obtain ⟨b,_,n⟩ := i [a]
  have g : atom b = atom a := ((u b).resolve_left p).symm.trans ((u a).resolve_left p)
  exact n (List.mem_singleton.mpr (Elem.atom.inj g))

theorem stage_varies (i : InfiniteType I) : Varies (Stage (I:=I)) := by
  obtain ⟨e,j,_⟩ := inject_nat i
  have inj : Function.Injective (fun n => Stage (e n)) := by
    intro n k t
    have p : Stage (e n) (atom (e n)) := .inr rfl
    change Stage (e n) = Stage (e k) at t
    rw [t] at p
    rcases p with (g | ⟨_,g⟩) | g
    · contradiction
    · contradiction
    · exact j (Elem.atom.inj g)
  intro F
  obtain ⟨_,⟨n,rfl⟩,b⟩ := infinite_range inj F
  exact ⟨_,⟨e n,rfl⟩,b⟩

theorem stage_realizes (i : InfiniteType I) :
    Realizes (law I).op (Core I) ExceptThree Stage := by
  refine ⟨stage_core i,?_⟩
  intro h
  constructor
  · rintro ⟨p,d⟩
    refine ⟨p, fun x => ⟨fun u _ => u.mono fun _ z => .inl z,?_⟩⟩
    intro u
    by_cases t : h = 1
    · subst h
      exact Word.one.mpr ((stage_core i x).mpr fun j => Word.one.mp (u j))
    have x0 : x = zero := by
      by_cases k : h = 2
      · subst h
        exact stage_common i u
      · obtain ⟨j,_,_⟩ := i []
        exact long_trivial (by omega) (u j)
    rw [x0]
    exact core_word p
  · rintro ⟨p,g⟩
    refine ⟨p,?_⟩
    intro e
    subst h
    have t := (g cube).mpr (fun j => cube_word j)
    have : (cube : Elem I) = zero := core_trivial (by omega) t
    contradiction

theorem forces_size (r : InFamily Q (law I) (Core I) X) (two : X 2) (three : ¬ X 3) :
    ∃ f : I → Q, Function.Injective f := by
  obtain ⟨A,_,g⟩ := r
  obtain ⟨x,b,s⟩ := g.bad (h:=3) ⟨by omega,three⟩
  have nz : x ≠ zero := by
    intro t
    subst x
    exact b (core_word (by omega))
  have p : ∀ i : I, ∃ q, ¬ Word mul (A q) 2 (pair i) := by
    intro i
    apply g.avoid two
    intro u
    have t : pair i = zero := core_trivial (by omega) u
    contradiction
  let f := fun i => (p i).choose
  have forced : ∀ i j, A (f i) (atom j) → j = i :=
    fun i _ t => atom_forced (fun z h => (g.core z).mp h (f i)) (p i).choose_spec t
  refine ⟨f,?_⟩
  intro i j e
  obtain ⟨k,d⟩ := needs_atom (s (f i)) nz
  exact (forced i k d).symm.trans (forced j k (e ▸ d))

/-- A cardinal threshold for Problem 2, even with a commutative semigroup.
For this explicit core, exactly the positive orders except 3 are attainable
as a spectrum iff the index type Q has cardinality at least that of I. -/
theorem cardinal_threshold (i : InfiniteType I) :
    InFamily Q (law I) (Core I) ExceptThree ↔ ∃ f : I → Q, Function.Injective f := by
  constructor
  · intro r
    exact forces_size r ⟨by omega,by omega⟩ (fun e => e.2 rfl)
  · rintro ⟨f,j⟩
    obtain ⟨k,_,_⟩ := i []
    have pick : ∀ q, ∃ t, ∀ b, q = f b → t = b := by
      intro q
      by_cases h : ∃ b, q = f b
      · obtain ⟨a,rfl⟩ := h
        exact ⟨a,fun _ e => j e⟩
      · exact ⟨k,fun b r => False.elim (h ⟨b,r⟩)⟩
    let e := fun q => (pick q).choose
    have s : Function.Surjective e := fun a => ⟨f a,(pick (f a)).choose_spec a rfl⟩
    exact ⟨_,(stage_varies i).pull e s,(stage_realizes i).pull e s⟩

end

end Threshold

#print axioms problem_two
#print axioms large_index
#print axioms countable_core
#print axioms Threshold.assoc
#print axioms Threshold.comm
#print axioms Threshold.forces_size
#print axioms Threshold.cardinal_threshold

end General
end ProductIntersections
