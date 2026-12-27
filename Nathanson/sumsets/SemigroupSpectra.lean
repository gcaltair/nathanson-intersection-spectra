import Std

/-!
# A fixed-core criterion for product intersection sets

For Problem 6 in M. B. Nathanson, arXiv:2604.04781v3, Section 2.
No countability, identity, commutativity or cancellation is assumed.
The ordered product is left-associated, valid for arbitrary semigroups.
Because no reassociation is used, the results work for any binary law.

Main declaration: `problem_six`, with the literal definition of the
spectrum and with positive indices. The more general `classification`
and `restricted_classification` use only the positive part of any X.

Further results: `one_at_a_time`, `erase_all`, `minimum_spectrum`,
`forced_iff`, `implication_iff`, `impossible_iff`, `group_minimum`.
The proofs use only the standard library.
-/

set_option autoImplicit false
namespace ProductIntersections
universe u
section

abbrev Family (S : Type u) := S → Prop
abbrev Law (S : Type u) := S → S → S
variable {S : Type u}

def Value (op : Law S) (L : List S) (x : S) : Prop :=
  ∃ a R, L = a :: R ∧ R.foldl op a = x

def Word (op : Law S) (P : Family S) (h : Nat) (x : S) : Prop :=
  ∃ L : List S, L.length = h ∧ Value op L x ∧ ∀ z ∈ L, P z

def Outside (B C : Family S) : Prop := ∀ z, B z → ¬ C z

def Unbounded (B : Family S) : Prop := ∀ F : List S, ∃ z, B z ∧ z ∉ F

def Without (B : Family S) (F : List S) : Family S := fun z => B z ∧ z ∉ F

def Avail (C B : Family S) (F : List S) : Family S := fun z => C z ∨ Without B F z

/-- A matching of size n in the hypergraph of representations of x.
The vertices are elements of B outside C. After choosing one word, remove
all its letters from the supply B and keep the entire core C available. -/
def Pack (op : Law S) (C : Family S) (h : Nat) (x : S) : Nat → Family S → Prop
  | 0, _ => True
  | n + 1, B =>
    ∃ L : List S, L.length = h ∧ Value op L x ∧
      (∀ z ∈ L, C z ∨ B z) ∧ Pack op C h x n (Without B L)

/-- At each product outside the core power the matching sizes are bounded.
The bound may depend on x. -/
def Good (op : Law S) (C B : Family S) (h : Nat) : Prop :=
  ∀ x, ¬ Word op C h x → ∃ n, ¬ Pack op C h x n B

/-- No finite set of non-core letters meets all the representations. -/
def Resists (op : Law S) (C B : Family S) (h : Nat) (x : S) : Prop :=
  ∀ F, Word op (Avail C B F) h x

variable {op : Law S} {C B P D : Family S} {h n q k : Nat} {x : S} {F : List S}

theorem Word.mono (w : Word op P h x) (inc : ∀ z, P z → D z) : Word op D h x := by
  obtain ⟨L, l, v, r⟩ := w
  exact ⟨L,l,v,fun z hz => inc z (r z hz)⟩

theorem Word.one : Word op P 1 x ↔ P x := by
  constructor
  · rintro ⟨_, e, ⟨a,R,rfl,rfl⟩, p⟩
    have : R = [] := List.eq_nil_of_length_eq_zero (by simpa using e)
    subst R
    exact p a (by simp)
  · intro p
    exact ⟨[x], rfl, ⟨x,[],rfl,rfl⟩, by simpa⟩

theorem Resists.mono (r : Resists op C B h x) (inc : ∀ z, B z → D z) :
    Resists op C D h x := by
  intro F
  apply (r F).mono
  rintro z (c | ⟨b,zf⟩)
  · exact .inl c
  · exact .inr ⟨inc z b,zf⟩

theorem Resists.pack (r : Resists op C B h x) (n : Nat) : Pack op C h x n B := by
  induction n generalizing B with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨L,l,v,p⟩ := r []
    refine ⟨L,l,v,?_,ih ?_⟩
    · intro z hz
      exact (p z hz).imp_right And.left
    · intro F
      apply (r (L ++ F)).mono
      rintro z (c | ⟨b,f⟩)
      · exact .inl c
      · exact .inr ⟨⟨b,fun e => f (List.mem_append_left F e)⟩,
          fun e => f (List.mem_append_right L e)⟩

theorem Pack.bound (p : Pack op C h x n B) (a : ¬ Word op (Avail C B F) h x) :
    n ≤ F.length := by
  induction n generalizing F B with
  | zero => omega
  | succ n ih =>
    obtain ⟨L,l,v,m,t⟩ := p
    have hit : ∃ z ∈ L, z ∈ F := by
      apply Classical.byContradiction
      intro e
      apply a
      refine ⟨L,l,v,fun z hz => ?_⟩
      exact (m z hz).imp_right fun b => ⟨b,fun f => e ⟨z,hz,f⟩⟩
    obtain ⟨z,zL,zF⟩ := hit
    obtain ⟨U,V,rfl⟩ := List.append_of_mem zF
    have b : n ≤ (U ++ V).length := by
      apply ih t
      intro w
      apply a
      apply w.mono
      rintro y (c | ⟨⟨d,nL⟩,nF⟩)
      · exact .inl c
      · refine .inr ⟨d,?_⟩
        intro g
        rcases List.mem_append.mp g with g | g
        · exact nF (List.mem_append_left V g)
        · rcases List.mem_cons.mp g with rfl | g
          · exact nL zL
          · exact nF (List.mem_append_right U g)
    simp only [List.length_append, List.length_cons] at b ⊢
    omega

theorem matching_iff : Resists op C B h x ↔ ∀ n, Pack op C h x n B := by
  refine ⟨fun r n => r.pack n, fun p F => ?_⟩
  apply Classical.byContradiction
  intro e
  have := (p (F.length+1)).bound e
  omega

theorem good_iff : Good op C B h ↔ ∀ x, ¬ Word op C h x → ¬ Resists op C B h x := by
  constructor
  · intro g x bad r
    obtain ⟨n,p⟩ := g x bad
    exact p (r.pack n)
  · intro g x bad
    apply Classical.byContradiction
    intro e
    apply g x bad
    apply matching_iff.mpr
    exact fun n => Classical.byContradiction fun p => e ⟨n,p⟩

theorem Good.thin (g : Good op C B h) (inc : ∀ z, D z → B z) : Good op C D h :=
  good_iff.mpr fun x a r => good_iff.mp g x a (r.mono inc)

theorem Good.one (op : Law S) (C B : Family S) : Good op C B 1 := by
  apply good_iff.mpr
  intro x a r
  rcases Word.one.mp (r [x]) with c | ⟨_,z⟩
  · exact a (Word.one.mpr c)
  · exact z (by simp)

end

section
variable {S : Type u}

def Decreasing (A : Nat → Family S) : Prop :=
  ∀ i j : Nat, i ≤ j → ∀ z, A j z → A i z

def Drop (A : Nat → Family S) (q : Nat) : Prop :=
  ∃ z, A q z ∧ ¬ A (q+1) z

/-- These are precisely the chains of Section 2 of Nathanson's paper.
Index q here denotes q+1 in the paper. -/
def Asymptotic (A : Nat → Family S) : Prop :=
  Decreasing A ∧ ∀ q, ∃ j, q ≤ j ∧ Drop A j

def HasCore (A : Nat → Family S) (C : Family S) : Prop :=
  ∀ z, C z ↔ ∀ q, A q z

def EqualAt (op : Law S) (A : Nat → Family S) (C : Family S) (h : Nat) : Prop :=
  ∀ x, (∀ q, Word op (A q) h x) ↔ Word op C h x

def Spectrum (op : Law S) (A : Nat → Family S) (C : Family S) (X : Nat → Prop) : Prop :=
  ∀ h, 0 < h → (X h ↔ EqualAt op A C h)

def Permitted (C D : Family S) (A : Nat → Family S) : Prop :=
  ∀ q z, A q z → C z ∨ D z

/-- An optional restriction: the chain must stay in C ∪ D. -/
def AchievableIn (op : Law S) (C D : Family S) (X : Nat → Prop) : Prop :=
  ∃ A, Asymptotic A ∧ HasCore A C ∧ Spectrum op A C X ∧ Permitted C D A

/-- Membership of X in the family asked for in Problem 6. -/
def Achievable (op : Law S) (C : Family S) (X : Nat → Prop) : Prop :=
  ∃ A, Asymptotic A ∧ HasCore A C ∧ Spectrum op A C X

def Matches (op : Law S) (C B : Family S) (X : Nat → Prop) : Prop :=
  ∀ h, 0 < h → (X h ↔ Good op C B h)

variable {op : Law S} {C B D : Family S} {A : Nat → Family S}
  {X : Nat → Prop} {h n q k : Nat} {x : S}

theorem Asymptotic.extra (a : Asymptotic A) (c : HasCore A C) (q : Nat) :
    ∃ z, A q z ∧ ¬ C z := by
  obtain ⟨j,qj,z,p,r⟩ := a.2 q
  exact ⟨z,a.1 q j qj z p,fun e => r ((c z).mp e (j+1))⟩

theorem Decreasing.avoid (d : Decreasing A) (c : HasCore A C) (F : List S) :
    ∃ q, ∀ z ∈ F, A q z → C z := by
  induction F with
  | nil => exact ⟨0,by simp⟩
  | cons x F ih =>
    obtain ⟨q,qF⟩ := ih
    have : ∃ n, A n x → C x := by
      apply Classical.byContradiction
      intro e
      have g : ∀ j, A j x :=
        fun j => Classical.byContradiction fun b => e ⟨j,fun p => False.elim (b p)⟩
      exact e ⟨0, fun _ => (c x).mpr g⟩
    obtain ⟨n,nx⟩ := this
    refine ⟨q+n,?_⟩
    intro z hz p
    rcases List.mem_cons.mp hz with rfl | zF
    · exact nx (d _ _ (by omega) z p)
    · exact qF z zF (d _ _ (by omega) z p)

theorem Asymptotic.unbounded (a : Asymptotic A) (c : HasCore A C) (q : Nat) :
    Unbounded (fun z => A q z ∧ ¬ C z) := by
  intro F
  obtain ⟨n,g⟩ := a.1.avoid c F
  obtain ⟨z,p,r⟩ := a.extra c (n+q)
  exact ⟨z,⟨a.1 q _ (by omega) z p,r⟩,
    fun f => r (g z f (a.1 n _ (by omega) z p))⟩

theorem HasCore.lift (c : HasCore A C) (w : Word op C h x) (q : Nat) :
    Word op (A q) h x :=
  w.mono fun z p => (c z).mp p q

theorem HasCore.bad (c : HasCore A C) (fail : ¬ EqualAt op A C h) :
    ∃ x, ¬ Word op C h x ∧ ∀ q, Word op (A q) h x := by
  apply Classical.byContradiction
  intro e
  apply fail
  intro x
  exact ⟨fun u => Classical.byContradiction (fun v => e ⟨x,v,u⟩),fun w q => c.lift w q⟩

theorem narrow_good (a : Decreasing A) (c : HasCore A C)
    (limit : Permitted C B A) (g : Good op C B h) : EqualAt op A C h := by
  intro x
  refine ⟨?_,fun w q => c.lift w q⟩
  intro p
  apply Classical.byContradiction
  intro bad
  apply good_iff.mp g x bad
  intro F
  obtain ⟨q,e⟩ := a.avoid c F
  apply (p q).mono
  intro z hz
  by_cases b : C z
  · exact .inl b
  · exact .inr ⟨(limit q z hz).resolve_left b,fun f => b (e z f hz)⟩

theorem unrestricted : Achievable op C X ↔ AchievableIn op C (fun z => ¬ C z) X := by
  constructor
  · rintro ⟨A,a,c,g⟩
    exact ⟨A,a,c,g,fun _ z _ => Classical.em (C z)⟩
  · rintro ⟨A,a,c,g,_⟩
    exact ⟨A,a,c,g⟩

/-! ## Schedule for sampling finite witnesses -/
def code (a b : Nat) := (a+b)*(a+b)+a

theorem code_lt {a b c d : Nat} (lt : a+b < c+d) : code a b < code c d := by
  have m := Nat.mul_le_mul lt lt
  rw [Nat.succ_mul, Nat.mul_succ] at m
  unfold code
  omega

theorem code_inj {a b c d : Nat} (e : code a b = code c d) : a = c ∧ b = d := by
  have h : a+b = c+d := by
    have h₁ : ¬ a+b < c+d := fun u => (Nat.ne_of_lt (code_lt u)) e
    have h₂ : ¬ c+d < a+b := fun u => (Nat.ne_of_lt (code_lt u)) e.symm
    omega
  unfold code at e
  rw [h] at e
  omega

theorem code_ge (a b : Nat) : a+b ≤ code a b := by
  unfold code
  by_cases p : 0 < a+b
  · have := Nat.le_mul_of_pos_right (a+b) p
    omega
  · omega

noncomputable def task (n : Nat) : Nat := by
  classical
  exact if e : ∃ a b, n = code a b then e.choose else 0

theorem scheduled (h q : Nat) : ∃ n, q ≤ n ∧ task n = h := by
  have e : ∃ a b, code h q = code a b := ⟨h,q,rfl⟩
  have := code_ge h q
  refine ⟨code h q,by omega,?_⟩
  unfold task
  rw [dite_eq_left e]
  obtain ⟨b,p⟩ := e.choose_spec
  exact (code_inj p).1.symm

def Omitted (X : Nat → Prop) (h : Nat) := 0 < h ∧ ¬ X h

theorem labels (X : Nat → Prop) (defaultValue : S) (R : Nat → S → Prop)
    (haveR : ∀ h, Omitted X h → ∃ x, R h x) :
    ∃ w : Nat → S, ∀ h, Omitted X h → R h (w h) := by
  have pick : ∀ h, ∃ x, Omitted X h → R h x := by
    intro h
    by_cases t : Omitted X h
    · obtain ⟨x,e⟩ := haveR h t
      exact ⟨x,fun _ => e⟩
    · exact ⟨defaultValue,fun e => False.elim (t e)⟩
  exact ⟨fun h => (pick h).choose,fun h => (pick h).choose_spec⟩

structure Sample (op : Law S) (C : Family S) (X : Nat → Prop)
    (w : Nat → S) (n : Nat) (P : Family S) (L : List S) : Prop where
  uses : ∀ z ∈ L, P z
  extra : ∃ z ∈ L, ¬ C z
  witness : Omitted X (task n) → Word op (fun z => z ∈ L) (task n) (w (task n))

theorem sampling {P : Family S} {w : Nat → S} (extra : ∃ z, P z ∧ ¬ C z)
    (target : Omitted X (task n) → Word op P (task n) (w (task n))) :
    ∃ L, Sample op C X w n P L := by
  obtain ⟨z,p,c⟩ := extra
  by_cases o : Omitted X (task n)
  · obtain ⟨L,l,v,g⟩ := target o
    refine ⟨z::L,?_,⟨z,by simp,c⟩,fun _ => ⟨L,l,v,fun t ht => ?_⟩⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | aL
      · exact p
      · exact g a aL
    · exact List.mem_cons_of_mem _ ht
  · exact ⟨[z],by simpa,⟨z,by simp,c⟩,fun f => False.elim (o f)⟩

end

section
variable {S : Type u} {op : Law S} {C B D : Family S} {A : Nat → Family S}
  {X : Nat → Prop} {h n q k : Nat} {x : S}

def seen (L : Nat → List S) : Nat → List S
  | 0 => []
  | n+1 => seen L n ++ L n

theorem in_seen {L : Nat → List S} (lt : n < q) (m : x ∈ L n) : x ∈ seen L q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [seen]
    by_cases e : n = q
    · subst q
      exact List.mem_append_right _ m
    · exact List.mem_append_left _ (ih (by omega))

def Covered (B : Family S) : Prop :=
  ∃ L : Nat → List S, ∀ z, B z → ∃ n, z ∈ L n

/-- Select a single infinite supply of outsiders which respects all the positive
and negative requirements simultaneously. It may be smaller than A₀ ∖ C. -/
theorem extract_supply (a : Asymptotic A) (c : HasCore A C) (spec : Spectrum op A C X)
    (lim : Permitted C D A) :
    ∃ B, Outside B C ∧ (∀ z, B z → D z) ∧ Unbounded B ∧ Covered B ∧ Matches op C B X := by
  obtain ⟨z,_,_⟩ := a.extra c 0
  have bad : ∀ h, Omitted X h → ∃ x, ¬ Word op C h x ∧ ∀ q, Word op (A q) h x :=
    fun h o => c.bad fun e => o.2 ((spec h o.1).mpr e)
  obtain ⟨w,hw⟩ := labels X z _ bad
  have chooseL : ∀ n, ∃ L, Sample op C X w n (A n) L :=
    fun n => sampling (a.extra c n) (fun o => (hw _ o).2 n)
  let L := fun n => (chooseL n).choose
  have p : ∀ n, Sample op C X w n (A n) (L n) := fun n => (chooseL n).choose_spec
  let B := fun z => ¬ C z ∧ ∃ n, z ∈ L n
  refine ⟨B, fun _ g => g.1, ?_, ?_, ⟨L,fun _ p => p.2⟩, ?_⟩
  · rintro t ⟨u,n,e⟩
    exact (lim n t ((p n).uses t e)).resolve_left u
  · intro F
    obtain ⟨n,g⟩ := a.1.avoid c F
    obtain ⟨v,e,r⟩ := (p n).extra
    exact ⟨v,⟨r,n,e⟩,fun f => r (g v f ((p n).uses v e))⟩
  · intro h pos
    constructor
    · intro yes
      apply good_iff.mpr
      intro x b r
      apply b
      apply ((spec h pos).mp yes x).mp
      intro q
      apply (r (seen L q)).mono
      rintro t (tC | ⟨⟨_,n,m⟩,e⟩)
      · exact (c t).mp tC q
      · have : q ≤ n := Nat.le_of_not_lt fun lt => e (in_seen lt m)
        exact a.1 q n this t ((p n).uses t m)
    · intro g
      apply Classical.byContradiction
      intro no
      have o : Omitted X h := ⟨pos,no⟩
      apply good_iff.mp g (w h) (hw h o).1
      intro F
      obtain ⟨q,qF⟩ := a.1.avoid c F
      obtain ⟨n,qn,e⟩ := scheduled h q
      have m := (p n).witness
      rw [e] at m
      apply (m o).mono
      intro t tL
      by_cases b : C t
      · exact .inl b
      · exact .inr ⟨⟨b,n,tL⟩,
          fun f => b (qF t f (a.1 q n qn t ((p n).uses t tL)))⟩

end

section
variable {S : Type u} {op : Law S} {C B D : Family S} {A : Nat → Family S}
  {X : Nat → Prop} {h n q k : Nat} {x : S}

def build (P : Nat → List S → List S) : Nat → List S
  | 0 => []
  | n+1 => build P n ++ P n (build P n)

theorem build_eq (P : Nat → List S → List S) (n : Nat) :
    build P n = seen (fun i => P i (build P i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [build,seen]
    exact congrArg (fun L => L ++ P n (build P n)) ih

def Tail (C : Family S) (L : Nat → List S) (q : Nat) : Family S :=
  fun z => C z ∨ ∃ n, q ≤ n ∧ z ∈ L n

def FiniteSteps (A : Nat → Family S) : Prop :=
  ∀ q, Drop A q ∧ ∃ F : List S, ∀ z, A q z → ¬ A (q+1) z → z ∈ F

theorem bad_supply (g : ¬Good op C B h) : ∃ x, ¬ Word op C h x ∧ Resists op C B h x := by
  apply Classical.byContradiction
  intro r
  exact g (good_iff.mpr fun z c t => r ⟨z,c,t⟩)

/-- A single chain realizes the exact matching spectrum. It can be taken
strictly decreasing, with finitely many letters deleted at each step. -/
theorem realize_supply (out : Outside B C) (inf : Unbounded B) (matchX : Matches op C B X) :
    ∃ A, Asymptotic A ∧ HasCore A C ∧ Spectrum op A C X ∧ Permitted C B A ∧
      FiniteSteps A := by
  obtain ⟨z,_,_⟩ := inf []
  have bad : ∀ h, Omitted X h → ∃ x, ¬ Word op C h x ∧ Resists op C B h x :=
    fun h o => bad_supply fun g => o.2 ((matchX h o.1).mpr g)
  obtain ⟨w,hw⟩ := labels X z _ bad
  have chooseP : ∀ n F, ∃ L, Sample op C X w n (Avail C B F) L := by
    intro n F
    obtain ⟨v,b,e⟩ := inf F
    exact sampling ⟨v,.inr ⟨b,e⟩,out v b⟩ fun o => (hw _ o).2 F
  let P := fun n F => (chooseP n F).choose
  let L := fun n => P n (build P n)
  have p : ∀ n, Sample op C X w n (Avail C B (seen L n)) (L n) := by
    intro n
    unfold L
    rw [← build_eq]
    exact (chooseP n (build P n)).choose_spec
  let A := Tail C L
  have d : Decreasing A := by
    rintro i j ij t (e | ⟨n,jn,m⟩)
    · exact .inl e
    · exact .inr ⟨n,Nat.le_trans ij jn,m⟩
  have gone : ∀ n t, t ∈ L n → ¬C t → ¬ A (n+1) t := by
    rintro n t m a (e | ⟨j,nj,u⟩)
    · exact a e
    · exact (((p j).uses t u).resolve_left a).2 (in_seen nj m)
  have fin : FiniteSteps A := by
    intro q
    obtain ⟨v,m,r⟩ := (p q).extra
    refine ⟨⟨v,.inr ⟨q,Nat.le_refl _,m⟩,gone q v m r⟩,L q,?_⟩
    rintro t (c | ⟨n,qn,m⟩) e
    · exact False.elim (e (.inl c))
    · by_cases j : n = q
      · subst n
        exact m
      · exact False.elim (e (.inr ⟨n,by omega,m⟩))
  have c : HasCore A C := by
    refine fun t => ⟨fun tc _ => .inl tc,?_⟩
    intro u
    rcases u 0 with r | ⟨n,_,m⟩
    · exact r
    · exact Classical.byContradiction fun b => gone n t m b (u _)
  have lim : Permitted C B A := by
    rintro q t (e | ⟨n,_,m⟩)
    · exact .inl e
    · exact ((p n).uses t m).imp_right And.left
  refine ⟨A, ⟨d,fun q => ⟨q,Nat.le_refl _,(fin q).1⟩⟩,c,?_,lim,fin⟩
  intro h pos
  refine ⟨fun yes => narrow_good d c lim ((matchX h pos).mp yes),?_⟩
  intro eq
  apply Classical.byContradiction
  intro no
  have o : Omitted X h := ⟨pos,no⟩
  apply (hw h o).1
  apply (eq (w h)).mp
  intro q
  obtain ⟨n,qn,e⟩ := scheduled h q
  have m := (p n).witness
  rw [e] at m
  exact (m o).mono fun _ u => .inr ⟨n,qn,u⟩

theorem restricted_classification :
    AchievableIn op C D X ↔
      ∃ B, Outside B C ∧ (∀ z, B z → D z) ∧ Unbounded B ∧ Matches op C B X := by
  constructor
  · rintro ⟨A,a,c,g,d⟩
    obtain ⟨B,b,db,i,_,m⟩ := extract_supply a c g d
    exact ⟨B,b,db,i,m⟩
  · rintro ⟨B,o,r,i,m⟩
    obtain ⟨A,a,c,g,d,_⟩ := realize_supply o i m
    exact ⟨A,a,c,g,fun q z p => (d q z p).imp_right (r z)⟩

/-- Complete static criterion for Problem 6. The matching test is imposed
on the same B for every order; separate choices for each h would be weaker. -/
theorem classification :
    Achievable op C X ↔ ∃ B, Outside B C ∧ Unbounded B ∧ Matches op C B X := by
  rw [unrestricted,restricted_classification]
  exact ⟨fun ⟨B,o,_,i,m⟩ => ⟨B,o,i,m⟩,fun ⟨B,o,i,m⟩ => ⟨B,o,o,i,m⟩⟩

end

section
variable {S : Type u} {op : Law S} {C B D : Family S} {A : Nat → Family S}
  {X : Nat → Prop} {h n q k : Nat} {x : S}

def Slot (L : Nat → List S) (n : Nat) (x : S) : Prop :=
  ∃ i j, n = code i j ∧ (L i)[j]? = some x

theorem Slot.unique {L : Nat → List S} {y : S} (p : Slot L n x) (r : Slot L n y) :
    x = y := by
  obtain ⟨i,j,e,u⟩ := p
  obtain ⟨a,b,d,v⟩ := r
  obtain ⟨rfl,rfl⟩ := code_inj (e.symm.trans d)
  exact Option.some.inj (u.symm.trans v)

def Lists (e : Nat → S) (B : Family S) : Prop :=
  Function.Injective e ∧ ∀ z, B z ↔ ∃ n, z = e n

theorem Covered.lists (small : Covered B) (inf : Unbounded B) : ∃ e, Lists e B := by
  obtain ⟨L,c⟩ := small
  have pick : ∀ n (F : List S), ∃ z, B z ∧ z ∉ F ∧
      ∀ x, B x → x ∉ F → Slot L n x → z = x := by
    intro n F
    by_cases r : ∃ x, B x ∧ x ∉ F ∧ Slot L n x
    · obtain ⟨z,p,q,u⟩ := r
      exact ⟨z,p,q,fun _ _ _ t => u.unique t⟩
    · obtain ⟨z,p,q⟩ := inf F
      exact ⟨z,p,q,fun x b f s => False.elim (r ⟨x,b,f,s⟩)⟩
  let P := fun n F => [(pick n F).choose]
  let U := build P
  let e := fun n => (pick n (U n)).choose
  have step : ∀ n, U (n+1) = U n ++ [e n] := fun _ => rfl
  have appears : ∀ n z, z ∈ U n ↔ ∃ i, i < n ∧ z = e i := by
    intro n
    induction n with
    | zero => simp [U,build]
    | succ n ih =>
      intro z
      rw [step,List.mem_append,List.mem_singleton,ih]
      constructor
      · rintro (⟨i,h,r⟩ | j)
        · exact ⟨i,by omega,r⟩
        · exact ⟨n,by omega,j⟩
      · rintro ⟨i,h,r⟩
        by_cases d : i=n
        · subst i
          exact .inr r
        · exact .inl ⟨i,by omega,r⟩
  have sep : ∀ i j, i < j → e i ≠ e j := by
    intro i j lt r
    exact (pick j (U j)).choose_spec.2.1 ((appears j _).mpr ⟨i,lt,r.symm⟩)
  refine ⟨e,?_,fun z => ⟨?_,?_⟩⟩
  · intro i j r
    have : ¬ i < j := fun u => sep _ _ u r
    have : ¬ j < i := fun u => sep _ _ u r.symm
    omega
  · intro b
    obtain ⟨i,m⟩ := c z b
    obtain ⟨j,s⟩ := List.mem_iff_getElem?.mp m
    let n := code i j
    by_cases f : z ∈ U n
    · obtain ⟨k,_,r⟩ := (appears n z).mp f
      exact ⟨k,r⟩
    · exact ⟨n,((pick n (U n)).choose_spec.2.2 z b f ⟨i,j,rfl,s⟩).symm⟩
  · rintro ⟨n,rfl⟩
    exact (pick n (U n)).choose_spec.1

def Erase (C : Family S) (e : Nat → S) (q : Nat) : Family S :=
  fun z => C z ∨ ∃ n, q ≤ n ∧ z = e n

def OneAtATime (A : Nat → Family S) : Prop :=
  ∀ q, ∃ z, A q z ∧ ∀ t, A (q+1) t ↔ (A q t ∧ t ≠ z)

/-- For a countably infinite supply *every* ordering of its letters gives the
same spectrum when the letters are removed one at a time. -/
theorem erase_all {e : Nat → S} (o : Outside B C) (l : Lists e B) (op : Law S) :
    Asymptotic (Erase C e) ∧ HasCore (Erase C e) C ∧
      Spectrum op (Erase C e) C (Good op C B) ∧ Permitted C B (Erase C e) ∧
        OneAtATime (Erase C e) := by
  let A := Erase C e
  have out : ∀ q, ¬ C (e q) := fun q => o _ ((l.2 _).mpr ⟨q,rfl⟩)
  have d : Decreasing A := by
    rintro i j ij z (a | ⟨n,jn,r⟩)
    · exact .inl a
    · exact .inr ⟨n,Nat.le_trans ij jn,r⟩
  have gone : ∀ q, ¬ A (q+1) (e q) := by
    rintro q (a | ⟨n,h,r⟩)
    · exact out q a
    · have := l.1 r
      omega
  have now : ∀ q, A q (e q) := fun q => .inr ⟨q,Nat.le_refl _,rfl⟩
  have c : HasCore A C := by
    refine fun z => ⟨fun p _ => .inl p,?_⟩
    intro u
    rcases u 0 with v | ⟨n,_,rfl⟩
    · exact v
    · exact False.elim (gone n (u _))
  have lim : Permitted C B A := by
    rintro q z (p | ⟨n,_,r⟩)
    · exact .inl p
    · exact .inr ((l.2 z).mpr ⟨n,r⟩)
  refine ⟨⟨d,fun q => ⟨q,Nat.le_refl _,e q,now q,gone q⟩⟩, c, ?_, lim, ?_⟩
  · intro h _
    refine ⟨narrow_good d c lim,?_⟩
    intro eq
    apply good_iff.mpr
    intro z bad r
    apply bad
    apply (eq z).mp
    intro q
    apply (r (seen (fun i => [e i]) q)).mono
    rintro t (ct | ⟨b,nf⟩)
    · exact .inl ct
    · obtain ⟨n,rfl⟩ := (l.2 t).mp b
      exact .inr ⟨n,Nat.le_of_not_lt fun lt => nf (in_seen lt (by simp)),rfl⟩
  · intro q
    refine ⟨e q, now q, fun t => ⟨fun p => ⟨d q (q+1) (by omega) t p,?_⟩,?_⟩⟩
    · intro r
      subst t
      exact gone q p
    · rintro ⟨a,m⟩
      rcases a with ct | ⟨n,qn,p⟩
      · exact .inl ct
      · have : n ≠ q := fun r => m (p.trans (congrArg e r))
        exact .inr ⟨n,by omega,p⟩

theorem one_at_a_time (r : AchievableIn op C D X) :
    ∃ B, Outside B C ∧ (∀ z, B z → D z) ∧ Unbounded B ∧ Covered B ∧ Matches op C B X ∧
      ∃ A, Asymptotic A ∧ HasCore A C ∧ Spectrum op A C X ∧ Permitted C B A ∧
        OneAtATime A := by
  obtain ⟨A,a,c,s,d⟩ := r
  obtain ⟨B,o,db,i,b,m⟩ := extract_supply a c s d
  obtain ⟨e,l⟩ := b.lists i
  obtain ⟨u,v,g,t,j⟩ := erase_all o l op
  exact ⟨B,o,db,i,b,m,Erase C e,u,v,fun h p => (m h p).trans (g h p),t,j⟩

end

section
variable {S : Type u} {op : Law S} {C B D : Family S} {A : Nat → Family S}
  {X : Nat → Prop} {h n q k : Nat} {x : S}

/-! ## The minimum, forced orders and simultaneous tests -/

/-- No spectrum exists precisely when the complement of the core is finite. -/
theorem nonempty_family :
    (∃ X, Achievable op C X) ↔ Unbounded (fun z => ¬ C z) := by
  constructor
  · rintro ⟨X,s⟩ F
    obtain ⟨B,o,i,_⟩ := classification.mp s
    obtain ⟨z,b,f⟩ := i F
    exact ⟨z,o z b,f⟩
  · intro i
    exact ⟨_,classification.mpr ⟨_,fun _ u => u,i,fun _ _ => Iff.rfl⟩⟩

/-- Among chains restricted to C ∪ D there is always a least spectrum, as long
as D is an infinite set disjoint from C. Both assertions are simultaneous
over the positive orders, including when infinitely many are missing. -/
theorem minimum_spectrum (o : Outside D C) (inf : Unbounded D) (op : Law S) :
    AchievableIn op C D (Good op C D) ∧
      ∀ X, AchievableIn op C D X → ∀ h, 0 < h → Good op C D h → X h := by
  refine ⟨restricted_classification.mpr
    ⟨D,o,fun _ p => p,inf,fun _ _ => Iff.rfl⟩,?_⟩
  intro X s h pos g
  obtain ⟨B,_,d,_,m⟩ := restricted_classification.mp s
  exact (m h pos).mpr (g.thin d)

/-- An order forced for a given core is exactly an order where every outside
target has a finite set of outside letters meeting all its representations. -/
theorem forced_iff (pos : 0 < h) :
    (∀ X, Achievable op C X → X h) ↔
      ∀ x, ¬ Word op C h x → ∃ F, ¬ Word op (Avail C (fun z => ¬ C z) F) h x := by
  constructor
  · intro g x bad
    apply Classical.byContradiction
    intro e
    have r : Resists op C (fun z => ¬ C z) h x :=
      fun F => Classical.byContradiction fun y => e ⟨F,y⟩
    have inf : Unbounded (fun z => ¬ C z) := by
      intro F
      apply Classical.byContradiction
      intro f
      apply bad
      apply (r F).mono
      rintro z (c | ⟨d,n⟩)
      · exact c
      · exact False.elim (f ⟨z,d,n⟩)
    have hit := (minimum_spectrum (C:=C) (fun _ p => p) inf op).1
    exact good_iff.mp (g _ (unrestricted.mpr hit)) x bad r
  · intro b X s
    obtain ⟨B,o,_,m⟩ := classification.mp s
    apply (m h pos).mpr
    apply good_iff.mpr
    intro x a r
    obtain ⟨F,f⟩ := b x a
    exact f (r.mono o F)

def Bad (op : Law S) (C B : Family S) (h : Nat) : Prop :=
  ∃ x, ¬ Word op C h x ∧ ∀ n, Pack op C h x n B

theorem bad_iff : Bad op C B h ↔ ¬ Good op C B h := by
  constructor
  · rintro ⟨x,b,g⟩ y
    obtain ⟨n,e⟩ := y x b
    exact e (g n)
  · intro y
    obtain ⟨x,a,r⟩ := bad_supply y
    exact ⟨x,a,matching_iff.mp r⟩

def AllIn (K X : Nat → Prop) := ∀ h, 0 < h → K h → X h
def Hits (J X : Nat → Prop) := ∃ h, 0 < h ∧ J h ∧ X h

/-- Universal implication from all orders of K to at least one of J.
The test on the right is a containment test for classes of infinite
subsets. In particular, one can take J to be a singleton. -/
theorem implication_iff {K J : Nat → Prop} :
    (∀ X, AchievableIn op C D X → AllIn K X → Hits J X) ↔
      ∀ B, Outside B C → (∀ z, B z → D z) → Unbounded B →
        AllIn J (Bad op C B) → Hits K (Bad op C B) := by
  constructor
  · intro p B o d i omitted
    have a : AchievableIn op C D (Good op C B) := restricted_classification.mpr
      ⟨B,o,d,i,fun _ _ => Iff.rfl⟩
    apply Classical.byContradiction
    intro avoid
    have good : AllIn K (Good op C B) :=
      fun k kpos km => Classical.byContradiction fun r =>
        avoid ⟨k,kpos,km,bad_iff.mpr r⟩
    obtain ⟨j,jpos,jm,g⟩ := p _ a good
    exact bad_iff.mp (omitted j jpos jm) g
  · intro p X s g
    obtain ⟨B,o,d,i,m⟩ := restricted_classification.mp s
    apply Classical.byContradiction
    intro avoid
    have bad : AllIn J (Bad op C B) :=
      fun j jpos jm => bad_iff.mpr fun y => avoid ⟨j,jpos,jm,(m j jpos).mpr y⟩
    obtain ⟨k,kpos,km,v⟩ := p B o d i bad
    exact bad_iff.mp v ((m k kpos).mp (g k kpos km))

/-- A positive order can never be achieved exactly when every infinite
supply outside the core supports arbitrarily large matchings at some bad
product. The target can depend on the supply. -/
theorem impossible_iff (pos : 0 < h) :
    (¬ ∃ X, Achievable op C X ∧ X h) ↔
      ∀ B, Outside B C → Unbounded B → Bad op C B h := by
  constructor
  · intro a B o i
    exact bad_iff.mpr fun g =>
      a ⟨_,classification.mpr ⟨B,o,i,fun _ _ => Iff.rfl⟩,g⟩
  · rintro a ⟨X,s,g⟩
    obtain ⟨B,o,i,m⟩ := classification.mp s
    exact bad_iff.mp (a B o i) ((m h pos).mp g)

end

section
variable {S : Type u} {op : Law S} {C B D : Family S} {A : Nat → Family S}
  {X : Nat → Prop} {h n q k : Nat} {x : S}

theorem Word.snoc {y : S} (a : Word op B h x) (b : B y) : Word op B (h+1) (op x y) := by
  obtain ⟨_,l,⟨z,L,rfl,rfl⟩,m⟩ := a
  refine ⟨(z::L) ++ [y],by simp [← l],⟨z,L++[y],rfl,?_⟩,?_⟩
  · simp [List.foldl_append]
  · intro t r
    rcases List.mem_append.mp r with p | p
    · exact m t p
    · rw [List.mem_singleton.mp p]
      exact b

/-- A cofinite subset multiplied by itself is the whole semigroup. -/
def DensePairs (op : Law S) : Prop :=
  ∀ (F : List S) (x : S), ∃ a b, a ∉ F ∧ b ∉ F ∧ op a b = x

theorem DensePairs.full (d : DensePairs op) (F : List S) (x : S) (k : Nat) :
    Word op (fun z => z ∉ F) (k+2) x := by
  induction k generalizing x with
  | zero =>
    obtain ⟨a,b,f,g,rfl⟩ := d F x
    exact (Word.one (op:=op) (P:=fun z => z ∉ F) (x:=a) |>.mpr f).snoc g
  | succ k ih =>
    obtain ⟨a,b,_,g,rfl⟩ := d F x
    exact (ih a).snoc g

def BasisOrder (op : Law S) (C : Family S) (h : Nat) : Prop :=
  h = 1 ∨ ∀ x, Word op C h x

theorem dense_matches (d : DensePairs op) (C : Family S) :
    Matches op C (fun z => ¬ C z) (BasisOrder op C) := by
  intro h pos
  constructor
  · rintro (rfl | whole)
    · exact Good.one op C _
    · exact fun x bad => False.elim (bad (whole x))
  · intro g
    by_cases e : h = 1
    · exact .inl e
    right
    intro x
    apply Classical.byContradiction
    intro a
    apply good_iff.mp g x a
    intro F
    obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le (show 2 ≤ h by omega)
    rw [r,Nat.add_comm]
    apply (d.full F x k).mono
    intro z u
    exact (Classical.em (C z)).imp_right fun b => ⟨b,u⟩

/-- In particular this covers uncountable noncommutative groups. -/
structure GroupLaw (op : Law S) (e : S) (inv : S → S) : Prop where
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  one_left : ∀ a, op e a = a
  one_right : ∀ a, op a e = a
  inv_left : ∀ a, op (inv a) a = e
  inv_right : ∀ a, op a (inv a) = e

theorem GroupLaw.dense {e : S} {inv : S → S}
    (g : GroupLaw op e inv) (inf : Unbounded (fun _ : S => True)) : DensePairs op := by
  intro F x
  obtain ⟨a,_,f⟩ := inf (F ++ F.map (fun b => op x (inv b)))
  let b := op (inv a) x
  have r : op a b = x := by
    unfold b
    rw [← g.assoc, g.inv_right, g.one_left]
  have s : op x (inv b) = a := by
    rw [← r,g.assoc,g.inv_right,g.one_right]
  refine ⟨a,b, fun p => f (List.mem_append_left _ p),?_,r⟩
  intro p
  apply f
  exact List.mem_append_right _ (List.mem_map.mpr ⟨b,p,s⟩)

theorem group_minimum {e : S} {inv : S → S}
    (g : GroupLaw op e inv) (i : Unbounded (fun z => ¬ C z)) :
    Achievable op C (BasisOrder op C) ∧
      ∀ X, Achievable op C X → ∀ h, 0 < h → BasisOrder op C h → X h := by
  have inf : Unbounded (fun _ : S => True) := by
    intro F
    obtain ⟨z,_,f⟩ := i F
    exact ⟨z,True.intro,f⟩
  have m := dense_matches (g.dense inf) C
  refine ⟨classification.mpr ⟨_,fun _ p => p,i,m⟩,?_⟩
  intro X s h pos b
  exact (minimum_spectrum (C:=C) (fun _ v => v) i op).2
    X (unrestricted.mp s) h pos ((m h pos).mp b)

/-- A contrasting example: for left projection the number of ordered
representations can be infinite, but all positive orders always succeed. -/
theorem left_projection (i : Unbounded (fun z => ¬ C z)) :
    Achievable (fun a _ => a) C X ↔ ∀ h, 0 < h → X h := by
  have fold : ∀ (L : List S) (a : S), L.foldl (fun x _ => x) a = a := by
    intro L a
    induction L with
    | nil => rfl
    | cons _ _ ih => exact ih
  have all : ∀ B h, Good (fun a _ => a) C B h := by
    intro B h
    apply good_iff.mpr
    intro x u r
    obtain ⟨_,l,⟨a,R,rfl,v⟩,m⟩ := r [x]
    rw [fold] at v
    subst a
    rcases m x (by simp) with c | ⟨_,b⟩
    · apply u
      refine ⟨x :: List.replicate R.length x,by simpa using l,
        ⟨x,_,rfl,fold _ _⟩,?_⟩
      intro z f
      rcases List.mem_cons.mp f with rfl | v
      · exact c
      · rw [(List.mem_replicate.mp v).2]
        exact c
    · exact False.elim (b (by simp))
  constructor
  · intro s h p
    obtain ⟨B,_,_,m⟩ := classification.mp s
    exact (m h p).mpr (all B h)
  · intro p
    exact classification.mpr ⟨_,fun _ v => v,i,fun h q => ⟨fun _ => all _ h,fun _ => p h q⟩⟩

end

section
variable {S : Type u} {C B : Family S} {X : Nat → Prop} {h : Nat} {x : S}

/-- The other extreme occurs even for an associative and commutative
operation. When every binary product is e, only order 1 is attainable
for the empty core. -/
theorem constant_empty (e : S) (inf : Unbounded (fun _ : S => True)) :
    Achievable (fun _ _ => e) (fun _ : S => False) X ↔
      ∀ h, 0 < h → (X h ↔ h = 1) := by
  let op : Law S := fun _ _ => e
  let E := fun _ : S => False
  have pat : ∀ B : Family S, Unbounded B → ∀ h, 0 < h → (Good op E B h ↔ h = 1) := by
    intro B i h hp
    refine ⟨?_,fun v => v.symm ▸ Good.one op E B⟩
    intro g
    apply Classical.byContradiction
    intro neq
    have no : ¬ Word op E h e := by
      rintro ⟨_,_,⟨a,R,rfl,_⟩,p⟩
      exact p a (by simp)
    apply good_iff.mp g e no
    intro F
    obtain ⟨z,b,f⟩ := i F
    have u : Avail E B F z := .inr ⟨b,f⟩
    have r : ∀ n, Word op (Avail E B F) (n+2) e := by
      intro n
      induction n with
      | zero => exact (Word.one (op:=op) |>.mpr u).snoc u
      | succ n ih => exact ih.snoc u
    rw [show h = h-2+2 by omega]
    exact r _
  constructor
  · intro a h p
    obtain ⟨B,_,i,m⟩ := classification.mp a
    exact (m h p).trans (pat B i h p)
  · intro p
    exact classification.mpr ⟨_,fun _ _ v => v,inf,
      fun h u => (p h u).trans (pat _ inf h u).symm⟩

end

section
variable {S : Type u} {op : Law S} {C B D : Family S} {A : Nat → Family S}
  {X : Nat → Prop} {h n q k : Nat} {x : S}

/-! ## Comparison with the original definitions -/

structure SemigroupOn (S : Type u) where
  op : Law S
  assoc : ∀ a b c, op (op a b) c = op a (op b c)

/-- Consecutive inclusion and arbitrarily late changes, as in Section 2.
Nonempty sets and infinitely many distinct sets are spelled out as well.
They follow already from the other two conditions. -/
def OriginalChain (A : Nat → Family S) : Prop :=
  (∀ q, ∃ z, A q z) ∧ Unbounded (fun P => ∃ q, P = A q) ∧
  (∀ q z, A (q+1) z → A q z) ∧ ∀ q, ∃ j, q ≤ j ∧ A j ≠ A (j+1)

theorem original_chain : OriginalChain A ↔ Asymptotic A := by
  constructor
  · rintro ⟨_,_,d,infty⟩
    have dec : Decreasing A := by
      intro i j ij
      induction j with
      | zero =>
        rw [show i = 0 by omega]
        exact fun _ t => t
      | succ j ih =>
        by_cases t : i = j+1
        · rw [t]
          exact fun _ r => r
        · exact fun z r => ih (by omega) z (d j z r)
    refine ⟨dec,?_⟩
    intro q
    obtain ⟨j,a,p⟩ := infty q
    refine ⟨j,a,?_⟩
    apply Classical.byContradiction
    intro e
    apply p
    funext z
    apply propext
    exact ⟨fun u => Classical.byContradiction fun v => e ⟨z,u,v⟩,d j z⟩
  · rintro ⟨d,t⟩
    have later : ∀ i, ∃ j, i ≤ j ∧ ∀ k, j ≤ k → A k ≠ A i := by
      intro i
      obtain ⟨j,ij,z,u,v⟩ := t i
      refine ⟨j+1,by omega,?_⟩
      intro k jk p
      apply v
      apply d (j+1) k jk z
      rw [p]
      exact d i j ij z u
    refine ⟨?_,?_,fun q => d q (q+1) (by omega),?_⟩
    · intro q
      obtain ⟨j,ij,z,u,_⟩ := t q
      exact ⟨z,d q j ij z u⟩
    · intro F
      have avoid : ∃ q, ∀ k, q ≤ k → A k ∉ F := by
        induction F with
        | nil => exact ⟨0,by simp⟩
        | cons P F ih =>
          obtain ⟨q,r⟩ := ih
          by_cases a : ∃ i, P = A i
          · obtain ⟨i,rfl⟩ := a
            obtain ⟨j,_,p⟩ := later i
            refine ⟨j+q,fun k u m => ?_⟩
            exact (List.mem_cons.mp m).elim (p k (by omega)) (r k (by omega))
          · exact ⟨q,fun k u m =>
              (List.mem_cons.mp m).elim (fun e => a ⟨k,e.symm⟩) (r k u)⟩
      obtain ⟨q,p⟩ := avoid
      exact ⟨A q,⟨q,rfl⟩,p q (Nat.le_refl _)⟩
    · intro q
      obtain ⟨j,ij,z,u,v⟩ := t q
      exact ⟨j,ij,fun p => v (p ▸ u)⟩

/-- The literal spectrum in Problem 6, including exclusion of order zero. -/
def InFamily (m : SemigroupOn S) (C : Family S) (X : Nat → Prop) : Prop :=
  ∃ A, OriginalChain A ∧ (∀ z, (∀ q, A q z) ↔ C z) ∧
    ∀ h, X h ↔ 0 < h ∧ ∀ x, Word m.op C h x ↔ ∀ q, Word m.op (A q) h x

theorem in_family_iff {m : SemigroupOn S} :
    InFamily m C X ↔ (¬ X 0 ∧ Achievable m.op C X) := by
  constructor
  · rintro ⟨A,a,c,s⟩
    refine ⟨fun x => Nat.lt_irrefl 0 (((s 0).mp x).1),
      A,original_chain.mp a,fun z => (c z).symm,?_⟩
    intro h pos
    exact ⟨fun v x => (((s h).mp v).2 x).symm,
      fun t => (s h).mpr ⟨pos,fun x => (t x).symm⟩⟩
  · rintro ⟨b,A,a,c,s⟩
    refine ⟨A,original_chain.mpr a,fun z => (c z).symm,?_⟩
    intro h
    by_cases p : 0 < h
    · exact ⟨fun t => ⟨p,fun x => ((s h p).mp t x).symm⟩,
        fun t => (s h p).mpr fun x => (t.2 x).symm⟩
    · rw [show h = 0 by omega]
      exact ⟨fun y => False.elim (b y),fun y => False.elim (Nat.lt_irrefl 0 y.1)⟩

/-- Problem 6, arXiv:2604.04781v3. An exact characterization over all
semigroups and all prescribed subsets, including the empty subset. -/
theorem problem_six (m : SemigroupOn S) (C : Family S) (X : Nat → Prop) :
    InFamily m C X ↔
      ∃ B, Outside B C ∧ Unbounded B ∧
        ∀ h, X h ↔ 0 < h ∧
          ∀ x, ¬ Word m.op C h x → ∃ n, ¬ Pack m.op C h x n B := by
  rw [in_family_iff,classification]
  constructor
  · rintro ⟨b,B,o,i,g⟩
    refine ⟨B,o,i,?_⟩
    intro h
    by_cases p : 0 < h
    · exact ⟨fun v => ⟨p,(g h p).mp v⟩,fun v => (g h p).mpr v.2⟩
    · rw [show h = 0 by omega]
      exact ⟨fun y => False.elim (b y),fun y => False.elim (Nat.lt_irrefl 0 y.1)⟩
  · rintro ⟨B,o,i,g⟩
    exact ⟨fun t => Nat.lt_irrefl 0 (((g 0).mp t).1),
      B,o,i,fun h p => ⟨fun v => ((g h).mp v).2,fun v => (g h).mpr ⟨p,v⟩⟩⟩

end

#print axioms problem_six
#print axioms classification
#print axioms restricted_classification
#print axioms matching_iff
#print axioms one_at_a_time
#print axioms erase_all
#print axioms nonempty_family
#print axioms minimum_spectrum
#print axioms forced_iff
#print axioms implication_iff
#print axioms impossible_iff
#print axioms group_minimum
#print axioms left_projection
#print axioms constant_empty

end ProductIntersections
