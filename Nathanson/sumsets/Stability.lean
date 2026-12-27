import SemigroupSpectra

/-!
# Uniform stabilization for finite commuting cores

This strengthens the finite/cofinite conclusion for integers. The ambient
semigroup may be noncommutative. The finite core must be pairwise commuting
and contain one right-cancellable element. No hypothesis of monotonicity
on the family is needed. The threshold depends only on the core and law.

A separate result, constant_spectrum, applies to every prescribed core in
every semigroup in the setting of asymptotically decreasing chains.
The companion SemigroupSpectra.lean, built first, is the sole import.
-/

set_option autoImplicit false
namespace ProductIntersections.Stability
universe u v
section
variable {S : Type u}

/-! ## Dickson's lemma for words over a finite alphabet

In every sequence of words over a finite alphabet, a later word contains
an earlier one as a submultiset. The proof includes the selection lemma
for sequences of natural numbers. -/

def Cofinal (P : Nat → Prop) : Prop := ∀ n, ∃ k, n ≤ k ∧ P k

def chain (p : Nat → Nat) : Nat → Nat
  | 0 => p 0
  | n+1 => p (chain p n + 1)

theorem select_cofinal {P : Nat → Prop} (c : Cofinal P) :
    ∃ f : Nat → Nat, (∀ n, P (f n)) ∧ ∀ i j, i < j → f i < f j := by
  let p := fun n => (c n).choose
  have e : ∀ n, n ≤ p n ∧ P (p n) := fun n => (c n).choose_spec
  let f := chain p
  have step : ∀ n, f n < f (n+1) := fun n => (e (f n + 1)).1
  refine ⟨f,?_,?_⟩
  · rintro (_|n)
    · exact (e 0).2
    · exact (e (f n + 1)).2
  · intro i j ij
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases a : i = j
      · subst i
        exact step j
      · exact Nat.lt_trans (ih (by omega)) (step j)

theorem rising_subsequence (b : Nat → Nat) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧ ∀ i j, i < j → b (f i) ≤ b (f j) := by
  have c : Cofinal (fun k => ∀ n, k ≤ n → b k ≤ b n) := by
    intro m
    have lowest : ∀ d, (∃ i, m ≤ i ∧ b i < d) →
        ∃ k, m ≤ k ∧ ∀ n, k ≤ n → b k ≤ b n := by
      intro d
      induction d with
      | zero => rintro ⟨_,_,r⟩; omega
      | succ d ih =>
        rintro ⟨i,p,t⟩
        by_cases e : ∃ j, m ≤ j ∧ b j < d
        · exact ih e
        · exact ⟨i,p,fun n u => Nat.le_trans (by omega : b i ≤ d)
            (Nat.le_of_not_lt fun z => e ⟨n,Nat.le_trans p u,z⟩)⟩
    exact lowest (b m+1) ⟨m,Nat.le_refl _,by omega⟩
  obtain ⟨f,r,lt⟩ := select_cofinal c
  exact ⟨f,lt,fun i j ij => r i _ (Nat.le_of_lt (lt i j ij))⟩

theorem separate_one {a : S} {F L : List S} (p : L ⊆ a :: F) :
    ∃ k R, R ⊆ F ∧ L.Perm (List.replicate k a ++ R) := by
  induction L with
  | nil => exact ⟨0,[],by simp,.nil⟩
  | cons x L ih =>
    obtain ⟨k,R,s,e⟩ := ih (fun _ h => p (List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp (p (by simp : x ∈ x :: L)) with rfl | h
    · exact ⟨k+1,R,s,by rw [List.replicate_succ]; exact .cons _ e⟩
    · refine ⟨k,x::R,?_,(List.Perm.cons x e).trans ?_⟩
      · intro y m
        rcases List.mem_cons.mp m with rfl | m
        · exact h
        · exact s m
      · exact List.perm_append_comm_assoc [x] (List.replicate k a) R

theorem replicate_add (i j : Nat) (a : S) :
    List.replicate (i+j) a = List.replicate i a ++ List.replicate j a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,List.replicate_succ',List.replicate_succ' (n:=j),ih,List.append_assoc]

theorem dickson (F : List S) (L : Nat → List S) (p : ∀ n, L n ⊆ F) :
    ∃ i j U, i < j ∧ (L j).Perm (L i ++ U) := by
  induction F generalizing L with
  | nil =>
    have e : ∀ n, L n = [] := by
      intro n
      cases r : L n with
      | nil => rfl
      | cons a T =>
        have t : a ∈ L n := by rw [r]; simp
        exact False.elim (List.not_mem_nil (p n t))
    exact ⟨0,1,[],by omega,by rw [e,e]; exact .nil⟩
  | cons a F ih =>
    have select := fun n => separate_one (p n)
    let k := fun n => (select n).choose
    let R := fun n => (select n).choose_spec.choose
    have d : ∀ n, R n ⊆ F ∧ (L n).Perm (List.replicate (k n) a ++ R n) :=
      fun n => (select n).choose_spec.choose_spec
    obtain ⟨f,s,r⟩ := rising_subsequence k
    obtain ⟨i,j,U,lt,e⟩ := ih (fun n => R (f n)) (fun n => (d (f n)).1)
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (r i j lt)
    let T := List.replicate b a
    refine ⟨f i,f j,T ++ U,s i j lt,(d (f j)).2.trans ?_⟩
    apply List.Perm.trans _ ((d (f i)).2.symm.append_right _)
    rw [hb,replicate_add,List.append_assoc,List.append_assoc]
    apply List.Perm.append_left
    exact (e.append_left T).trans (List.perm_append_comm_assoc T (R (f i)) U)

end

section
variable {S : Type u} {m : SemigroupOn S} {C : Family S} {a x y : S} {L R : List S} {h : Nat}

def Commute (m : SemigroupOn S) (C : Family S) : Prop :=
  ∀ x y, C x → C y → m.op x y = m.op y x

def Cancel (m : SemigroupOn S) (a : S) : Prop :=
  ∀ x y, m.op x a = m.op y a → x = y

def Hole (m : SemigroupOn S) (C : Family S) (h : Nat) : Prop :=
  ∃ y, ¬ Word m.op C h y ∧ ∀ a, C a → Word m.op C (h+1) (m.op y a)

theorem perm_foldr (c : Commute m C) (p : L.Perm R) (d : ∀ z ∈ L, C z) (a : S) :
    L.foldr m.op a = R.foldr m.op a := by
  induction p with
  | nil => rfl
  | cons x _ ih =>
    rw [List.foldr_cons,List.foldr_cons,ih (fun z e => d z (List.mem_cons_of_mem _ e))]
  | swap x y L =>
    have r := c y x (d y (by simp)) (d x (by simp))
    simp only [List.foldr_cons,← m.assoc,r]
  | trans p _ ih₁ ih₂ =>
    exact (ih₁ d).trans (ih₂ (fun z e => d z (p.mem_iff.mpr e)))

theorem foldr_foldl (m : SemigroupOn S) (L : List S) (x a : S) :
    m.op x (L.foldr m.op a) = m.op (L.foldl m.op x) a := by
  induction L generalizing x with
  | nil => rfl
  | cons y L ih =>
    rw [List.foldr_cons,List.foldl_cons,← m.assoc,ih]

theorem value_foldr (v : Value m.op L x) (a : S) : L.foldr m.op a = m.op x a := by
  obtain ⟨b,T,rfl,rfl⟩ := v
  exact foldr_foldl m T b a

theorem commute_through (c : Commute m C) (ca : C a) (d : ∀ z ∈ L, C z) (y : S) :
    L.foldl m.op (m.op y a) = m.op (L.foldl m.op y) a := by
  induction L generalizing y with
  | nil => rfl
  | cons x L ih =>
    rw [List.foldl_cons,List.foldl_cons,m.assoc,c a x ca (d x (by simp)),
      ← m.assoc,ih (fun z e => d z (List.mem_cons_of_mem _ e))]

/-- Append a suffix to an existing word. -/
theorem extend_word (w : Word m.op C h x) (d : ∀ z ∈ L, C z) :
    Word m.op C (h+L.length) (L.foldl m.op x) := by
  induction L generalizing x h with
  | nil => exact w
  | cons z L ih =>
    rw [List.length_cons,List.foldl_cons,show h+(L.length+1) = h+1+L.length by omega]
    exact ih (w.snoc (d z (by simp))) (fun t u => d t (List.mem_cons_of_mem _ u))

theorem fill (u : ∀ z, C z → Word m.op C (h+1) (m.op x z))
    (d : ∀ z ∈ L, C z) (p : 0 < L.length) :
    Word m.op C (h+L.length) (L.foldl m.op x) := by
  cases L with
  | nil => simp at p
  | cons z L =>
    rw [List.length_cons,List.foldl_cons,show h+(L.length+1) = h+1+L.length by omega]
    exact extend_word (m:=m) (u z (d z (by simp))) (fun t v => d t (List.mem_cons_of_mem _ v))

/-- If one representation of y·a contains one of x·a as a submultiset,
then y is x times the extra factors. Only the core letters commute. -/
theorem strip_suffix (c : Commute m C) (ca : C a) (inj : Cancel m a)
    {U : List S} (d : ∀ z ∈ R, C z) (p : R.Perm (L ++ U))
    (xv : Value m.op L (m.op x a)) (yv : Value m.op R (m.op y a)) :
    y = U.foldl m.op x := by
  have u : ∀ z ∈ U, C z := fun z e => d z (p.mem_iff.mpr (List.mem_append_right L e))
  obtain ⟨t,T,rfl,r⟩ := xv
  apply inj
  apply inj
  rw [← value_foldr yv a,perm_foldr c p d a]
  have v : Value m.op ((t::T) ++ U) (U.foldl m.op (m.op x a)) :=
    ⟨t,T++U,rfl,by rw [List.foldl_append,r]⟩
  rw [value_foldr v a,commute_through c ca u x]

theorem bounded_holes (c : Commute m C) (ca : C a) (inj : Cancel m a)
    (finite : ∃ F : List S, ∀ z, C z → z ∈ F) :
    ∃ N, ∀ h, N ≤ h → ¬ Hole m C h := by
  apply Classical.byContradiction
  intro fail
  have co : Cofinal (Hole m C) := by
    intro n
    apply Classical.byContradiction
    intro p
    exact fail ⟨n,fun h nh t => p ⟨h,nh,t⟩⟩
  obtain ⟨k,p,s⟩ := select_cofinal co
  obtain ⟨F,f⟩ := finite
  let w := fun n => (p n).choose
  have outside : ∀ n, ¬ Word m.op C (k n) (w n) := fun n => (p n).choose_spec.1
  have g : ∀ n z, C z → Word m.op C (k n + 1) (m.op (w n) z) :=
    fun n => (p n).choose_spec.2
  let L := fun n => (g n a ca).choose
  have l : ∀ n, (L n).length = k n + 1 ∧
      Value m.op (L n) (m.op (w n) a) ∧ ∀ z ∈ L n, C z :=
    fun n => (g n a ca).choose_spec
  obtain ⟨i,j,U,lt,t⟩ := dickson F L (fun n z e => f z ((l n).2.2 z e))
  have eq := strip_suffix c ca inj (l j).2.2 t (l i).2.1 (l j).2.1
  have len := t.length_eq
  rw [List.length_append,(l i).1,(l j).1] at len
  have := s i j lt
  have d : ∀ z ∈ U, C z :=
    fun z e => (l j).2.2 z (t.mem_iff.mpr (List.mem_append_right _ e))
  apply outside j
  rw [eq,show k j = k i + U.length by omega]
  exact fill (g i) d (by omega)

end

section
variable {S : Type u} {Q : Type v} {m : SemigroupOn S} {C : Family S} {a : S}
  {A : Q → Family S} {X : Nat → Prop} {h : Nat}

def WithCore (C : Family S) (A : Q → Family S) : Prop :=
  ∀ z, C z ↔ ∀ q, A q z

def Success (m : SemigroupOn S) (C : Family S) (A : Q → Family S) (h : Nat) : Prop :=
  ∀ x, (∀ q, Word m.op (A q) h x) ↔ Word m.op C h x

def FiniteOrCofinite (X : Nat → Prop) : Prop :=
  (∃ N, ∀ h, N ≤ h → ¬ X h) ∨ (∃ N, ∀ h, N ≤ h → X h)

theorem local_descent (r : WithCore C A) (no : ¬ Hole m C h) (p : Success m C A (h+1)) :
    Success m C A h := by
  intro x
  refine ⟨?_,fun w q => w.mono fun z c => (r z).mp c q⟩
  intro u
  apply Classical.byContradiction
  intro b
  exact no ⟨x,b,fun z c => (p _).mp fun q => (u q).snoc ((r z).mp c q)⟩

/-- Choose the cutoff before choosing the family. Commutativity of the
core and right cancellation by one element suffice. -/
theorem uniform_descent (c : Commute m C) (ca : C a) (inj : Cancel m a)
    (finite : ∃ F : List S, ∀ z, C z → z ∈ F) :
    ∃ N, ∀ (R : Type v) (A : R → Family S), WithCore C A →
      ∀ h, N ≤ h → Success m C A (h+1) → Success m C A h := by
  obtain ⟨N,t⟩ := bounded_holes c ca inj finite
  exact ⟨N,fun _ _ r h e => local_descent r (t h e)⟩

theorem tail_dichotomy {N : Nat} (d : ∀ h, N ≤ h → X (h+1) → X h) :
    FiniteOrCofinite X := by
  by_cases e : ∃ j, N ≤ j ∧ ¬ X j
  · obtain ⟨j,nj,b⟩ := e
    left
    refine ⟨j,?_⟩
    intro h jh
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le jh
    induction k with
    | zero => exact b
    | succ k ih =>
      intro p
      apply ih (by omega)
      exact d (j+k) (by omega) p
  · exact .inr ⟨N,fun h t => Classical.byContradiction fun f => e ⟨h,t,f⟩⟩

/-- The set of successful positive orders of any family with this prescribed
core is finite or cofinite. The index set and family are arbitrary. -/
theorem finite_or_cofinite (c : Commute m C) (ca : C a) (inj : Cancel m a)
    (finite : ∃ F : List S, ∀ z, C z → z ∈ F) (r : WithCore C A)
    (s : ∀ h, 0 < h → (X h ↔ Success m C A h)) :
    FiniteOrCofinite X := by
  obtain ⟨N,t⟩ := bounded_holes c ca inj finite
  apply tail_dichotomy (N:=N+1)
  intro h nh a
  exact (s h (by omega)).mpr
    (local_descent r (t h (by omega)) ((s (h+1) (by omega)).mp a))

/-- In particular this holds for every nonempty finite core of every
abelian group, including torsion groups and uncountable groups. -/
theorem abelian_group {e : S} {inv : S → S}
    (g : GroupLaw m.op e inv) (comm : ∀ x y, m.op x y = m.op y x)
    (nonempty : ∃ a, C a) (finite : ∃ F : List S, ∀ z, C z → z ∈ F)
    (r : WithCore C A) (s : ∀ h, 0 < h → (X h ↔ Success m C A h)) :
    FiniteOrCofinite X := by
  obtain ⟨a,ca⟩ := nonempty
  apply finite_or_cofinite (m:=m) (fun x y _ _ => comm x y) ca _ finite r s
  intro x y eq
  have t := congrArg (fun z => m.op z (inv a)) eq
  simpa only [g.assoc,g.inv_right,g.one_right] using t

end

section
variable {S : Type u} {op : Law S} {C B D : Family S} {h : Nat}

/-! ## A homogeneous infinite subfamily

For the decreasing sequences of Problem 6, every infinite supply of letters
outside C has an infinite subset supporting just one attainable spectrum.
This holds without any finiteness or commutativity assumption. -/

theorem good_mod_finite (g : Good op C B h) (F : List S)
    (inc : ∀ z, D z → z ∉ F → B z) : Good op C D h := by
  apply good_iff.mpr
  intro x b r
  apply good_iff.mp g x b
  intro T
  apply (r (F++T)).mono
  rintro z (c | ⟨d,f⟩)
  · exact .inl c
  · exact .inr ⟨inc z d (fun e => f (List.mem_append_left _ e)),
      fun e => f (List.mem_append_right _ e)⟩

theorem infinite_without (i : Unbounded D) (F : List S) : Unbounded (Without D F) := by
  intro T
  obtain ⟨z,d,p⟩ := i (F++T)
  exact ⟨z,⟨d,fun e => p (List.mem_append_left _ e)⟩,fun e => p (List.mem_append_right _ e)⟩

def CanThin (op : Law S) (C D : Family S) (h : Nat) : Prop :=
  ∃ B, (∀ z, B z → D z) ∧ Unbounded B ∧ Good op C B h

noncomputable def chooseLevel (op : Law S) (C D : Family S) (h : Nat) : Family S := by
  classical
  exact if p : CanThin op C D h then p.choose else D

theorem chosen_level (op : Law S) (C D : Family S) (h : Nat) :
    (∀ z, chooseLevel op C D h z → D z) ∧
    (Unbounded D → Unbounded (chooseLevel op C D h)) ∧
    (CanThin op C D h → Good op C (chooseLevel op C D h) h) := by
  unfold chooseLevel
  by_cases p : CanThin op C D h
  · rw [dite_eq_left p]
    exact ⟨p.choose_spec.1,fun _ => p.choose_spec.2.1,fun _ => p.choose_spec.2.2⟩
  · rw [dite_eq_right p]
    exact ⟨fun _ r => r,fun t => t,fun q => False.elim (p q)⟩

noncomputable def levels (op : Law S) (C D : Family S) : Nat → Family S
  | 0 => D
  | n+1 => chooseLevel op C (levels op C D n) n

theorem levels_decrease (op : Law S) (C D : Family S) : Decreasing (levels op C D) := by
  intro i j ij
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij
  induction k with
  | zero => exact fun _ r => r
  | succ k ih =>
    intro z p
    apply ih (by omega) z
    exact (chosen_level op C _ (i+k)).1 z p

theorem levels_infinite (op : Law S) (C : Family S) (i : Unbounded D) (n : Nat) :
    Unbounded (levels op C D n) := by
  induction n with
  | zero => exact i
  | succ n ih => exact (chosen_level op C _ n).2.1 ih

theorem homogeneous (op : Law S) (out : Outside D C) (inf : Unbounded D) :
    ∃ B, (∀ z, B z → D z) ∧ Unbounded B ∧
      ∀ E : Family S, (∀ z, E z → B z) → Unbounded E → ∀ h, Good op C E h ↔ Good op C B h := by
  let L := levels op C D
  have d : Decreasing L := levels_decrease _ _ _
  have i : ∀ n, Unbounded (L n) := levels_infinite op C inf
  let P := fun n F => [(i n F).choose]
  let e := fun n => (i n (build P n)).choose
  have el : ∀ n, L n (e n) := fun n => (i n (build P n)).choose_spec.1
  have sep : ∀ j k, j < k → e j ≠ e k := by
    intro j k jk r
    apply (i k (build P k)).choose_spec.2
    have a : e k ∈ seen (fun n => P n (build P n)) k :=
      in_seen jk (List.mem_singleton.mpr r.symm)
    rw [← build_eq] at a
    exact a
  let B : Family S := fun z => ∃ n, z = e n
  have sub : ∀ z, B z → D z := by
    rintro z ⟨n,rfl⟩
    exact d 0 n (by omega) _ (el n)
  have l : Lists e B := by
    refine ⟨?_,fun _ => Iff.rfl⟩
    intro j k r
    have : ¬ j < k := fun t => sep j k t r
    have : ¬ k < j := fun t => sep k j t r.symm
    omega
  have b : Unbounded B := by
    have o : Outside B C := fun z p => out z (sub z p)
    obtain ⟨a,c,_,_,_⟩ := erase_all o l op
    intro F
    obtain ⟨z,⟨p,n⟩,f⟩ := a.unbounded c 0 F
    obtain ⟨k,_,r⟩ := p.resolve_left n
    exact ⟨z,⟨k,r⟩,f⟩
  let F := seen (fun n => [e n])
  have near : ∀ h z, B z → z ∉ F h → L h z := by
    rintro h z ⟨n,rfl⟩ p
    have hn : h ≤ n := Nat.le_of_not_lt (fun t => p (in_seen t (by simp)))
    exact d h n hn _ (el n)
  refine ⟨B,sub,b,?_⟩
  intro E inc a h
  refine ⟨?_,fun g => g.thin inc⟩
  intro g
  have test : CanThin op C (L h) h :=
    ⟨Without E (F h),fun z t => near h z (inc _ t.1) t.2,
      infinite_without a _,g.thin (fun _ t => t.1)⟩
  have next : Good op C (L (h+1)) h := (chosen_level op C _ h).2.2 test
  exact good_mod_finite next (F (h+1)) (near (h+1))

/-- Any infinite exterior supply admits a thinning on which every allowed
asymptotically strictly decreasing chain has the same spectrum.
The existence conjunct rules out vacuous uniformity. -/
theorem constant_spectrum (op : Law S) (out : Outside D C) (inf : Unbounded D) :
    ∃ B, (∀ z, B z → D z) ∧ Unbounded B ∧ AchievableIn op C B (Good op C B) ∧
      ∀ X, AchievableIn op C B X → ∀ h, 0 < h → (X h ↔ Good op C B h) := by
  obtain ⟨B,sub,b,g⟩ := homogeneous op out inf
  have o : Outside B C := fun z p => out z (sub z p)
  refine ⟨B,sub,b,(minimum_spectrum o b op).1,?_⟩
  intro X r h p
  obtain ⟨E,_,a,i,t⟩ := restricted_classification.mp r
  exact (t h p).trans (g E a i h)

end

#print axioms dickson
#print axioms bounded_holes
#print axioms uniform_descent
#print axioms finite_or_cofinite
#print axioms abelian_group
#print axioms homogeneous
#print axioms constant_spectrum

end ProductIntersections.Stability
