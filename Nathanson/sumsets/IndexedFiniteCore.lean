import ChainCompression

/-!
# Finite tables for the general, non-monotone problem

A uniform finite criterion for arbitrary families with a prescribed
nonempty finite core in an infinite abelian group, on any infinite index
set (Nathanson, Problem 2). As in PrescribedCore, the shape of the
infinite tail is a separate condition. The finite test for e > 0 uses
several tables and common witnesses. For e = 0, ChainCompression reduces
the question to the single-table test.
-/

set_option autoImplicit false
namespace AbelianSpectra
namespace Indexed
open ProductIntersections
universe u v

section
variable {G : Type u} [AddCommGroup G] {C F D A : Set G} {x y : G} {e N h k : Nat}

/-- All finite sums, including the empty sum. -/
def Span (F : Set G) := {x | ∃ h, x ∈ Sums F h}

theorem letter (p : x ∈ F) : x ∈ Span F := ⟨1,sum_one.mpr p⟩

theorem span_add (p : x ∈ Span F) (q : y ∈ Span F) : x+y ∈ Span F := by
  obtain ⟨i,p⟩ := p
  obtain ⟨j,q⟩ := q
  exact ⟨i+j,sum_add p q⟩

theorem span_mono (s : C ⊆ F) (p : x ∈ Span C) : x ∈ Span F := by
  obtain ⟨i,p⟩ := p
  exact ⟨i,sum_mono p s⟩

theorem span_finite (m : Modulus G e) (ep : 0 < e) (f : F.Finite) : (Span F).Finite := by
  induction F, f using Set.Finite.induction_on with
  | empty =>
    apply (Set.finite_singleton 0).subset
    rintro x ⟨h,p⟩
    cases h with
    | zero => exact sum_zero.mp p
    | succ h => obtain ⟨a,o,_⟩ := sum_succ.mp p; exact False.elim o
  | @insert a F _ _ ih =>
    have orbit : (Set.range (fun n : Nat => n • a)).Finite := by
      apply (finite_mix (· + ·) ((upto_fin e).image (fun n => n • a)) m.finite).subset
      rintro _ ⟨n,rfl⟩
      refine ⟨_,⟨n%e,(Nat.mod_lt _ ep).le,rfl⟩,_,⟨(n/e) • a,rfl⟩,?_⟩
      change (n%e) • a + e • ((n/e) • a) = n • a
      rw [← mul_nsmul,← add_nsmul,Nat.mul_comm (n/e) e,Nat.mod_add_div]
    apply (finite_mix (· + ·) orbit ih).subset
    rintro x ⟨h,p⟩
    have t : x ∈ Sums ({a} ∪ F) h := sum_mono p (fun _ u => u)
    obtain ⟨i,j,y,z,_,rfl,s,g⟩ := sum_split t
    exact ⟨y,⟨i,(sum_singleton s).symm⟩,z,⟨j,g⟩,rfl⟩

/-- One uniform word-length bound, valid for all choices of D. -/
theorem uniform_length (m : Modulus G e) (ep : 0 < e) (f : C.Finite) (zero : 0 ∈ C) :
    ∃ M, ∀ D ⊆ multiples G e, Span (C ∪ D) ⊆ Sums (C ∪ D) M := by
  classical
  let U : Set (Set G × G) := {p | p.1 ⊆ multiples G e ∧ p.2 ∈ Span (C ∪ p.1)}
  have small : U.Finite := by
    apply (finite_mix Prod.mk m.finite.powerset (span_finite m ep (f.union m.finite))).subset
    rintro ⟨D,x⟩ ⟨d,p⟩
    exact ⟨D,d,x,span_mono (Set.union_subset_union Set.Subset.rfl d) p,rfl⟩
  have ne : U.Nonempty := ⟨(∅,0),Set.empty_subset _,0,sums_zero _⟩
  let len := fun p : Set G × G =>
    if t : p.2 ∈ Span (C ∪ p.1) then Classical.choose t else 0
  obtain ⟨p,l⟩ := Set.Finite.exists_maximalFor len U small ne
  refine ⟨len p,?_⟩
  intro D d x s
  have a : len (D,x) ≤ len p := by
    rcases Nat.le_total (len (D,x)) (len p) with b | b
    · exact b
    · exact l.2 ⟨d,s⟩ b
  have t : x ∈ Sums (C ∪ D) (len (D,x)) := by
    dsimp only [len]
    rw [dite_eq_left s]
    exact Classical.choose_spec s
  exact pad_zero (.inl zero) t a

theorem weighted (ep : 0 < e) (zero : 0 ∈ C) (inc : C ⊆ A) (d : D ⊆ Sums A e)
    (p : x ∈ Sums (C ∪ D) h) : x ∈ Sums A (e*h) := by
  induction h generalizing x with
  | zero => rw [Nat.mul_zero,sum_zero.mp p]; exact sums_zero _
  | succ h ih =>
    obtain ⟨y,r,z,s,rfl⟩ := sum_succ.mp p
    rw [Nat.mul_succ,Nat.add_comm]
    apply sum_add _ (ih s)
    exact r.elim (fun t => pad_zero (inc zero) (sum_one.mpr (inc t)) ep) (fun t => d t)

/-- If some letters can be used at cost 1 and others at cost e, by order
N every sum they generate is already available. -/
def Saturated (C : Set G) (e N : Nat) :=
  ∀ D ⊆ multiples G e, ∀ A : Set G, C ⊆ A → D ⊆ Sums A e → Span (C ∪ D) ⊆ Sums A N

theorem saturation_exists (m : Modulus G e) (ep : 0 < e) (f : C.Finite) (z : 0 ∈ C) :
    ∃ N, Cutoff C e N ∧ Saturated C e N := by
  obtain ⟨n,c⟩ := cutoff_exists f z e
  obtain ⟨M,r⟩ := uniform_length m ep f z
  refine ⟨n+e*M,⟨by have := c.large; omega,by have := c.enough; omega,
    fun _ k => c.recover _ (by omega)⟩,?_⟩
  intro D sub A inc d x p
  exact pad_zero (inc z) (weighted ep z inc d (r D sub p)) (by omega)

end

section
variable {G : Type u} [AddCommGroup G] {C : Set G} {X : Nat → Prop} {e N h : Nat}
  {b x : G} {I : Set (Set G)} {L : I → Nat → Set G} {T : Nat → Set G}

/-- One branch of the finite test. Closure of its final row is only
required when N succeeds for the whole family. -/
structure Column (C : Set G) (e N : Nat) (b : G) (X : Nat → Prop) (T : Nat → Set G) :
    Prop where
  base : ∀ x, x ∈ T 0 ↔ x=0
  first : T 1 = C
  bounded : ∀ h, h ≤ N → T h ⊆ Sums (Alphabet C e N b) h
  plus : ∀ i j x y, i+j ≤ N → x ∈ T i → y ∈ T j → x+y ∈ T (i+j)
  stable : X N → ∀ x ∈ T N, ∀ y ∈ T N, x+y ∈ T N

structure Test (C : Set G) (e N : Nat) (b : G) (X : Nat → Prop)
    {I : Set (Set G)} (V : I → Nat → Set G) : Prop where
  col : ∀ i, Column C e N b X (V i)
  yes : ∀ h, 0 < h → h ≤ N → X h → ∀ x, (∀ i, x ∈ V i h) → x ∈ Sums C h
  no : ∀ h, 0 < h → h ≤ N → ¬ X h → ∃ x, x ∉ Sums C h ∧
    ∀ i, x ∈ V i h ∧ Admissible (V i) e h x

theorem Column.sums (p : Column C e N b X T) (cap : h ≤ N) (s : x ∈ Sums C h) : x ∈ T h := by
  induction h generalizing x with
  | zero => exact (p.base _).mpr (sum_zero.mp s)
  | succ h ih =>
    obtain ⟨a,u,z,v,rfl⟩ := sum_succ.mp s
    rw [Nat.add_comm]
    exact p.plus 1 h _ _ (by omega) (by rw [p.first]; exact u) (ih (by omega) v)

theorem Column.raise (p : Column C e N b X T) (z : 0 ∈ C) (cap : h ≤ N)
    (u : x ∈ T h) : x ∈ T N := by
  obtain ⟨k,r⟩ := Nat.exists_eq_add_of_le cap
  have w : (0:G) ∈ T k := p.sums (by omega) (pad_zero z (sums_zero _) (by omega))
  have t := p.plus h k x 0 (by omega) u w
  rw [← r,add_zero] at t
  exact t

theorem shifted (r : Compression.Bundle C X L) (a : G) :
    Compression.Bundle (Shift C a) X (fun i n => Shift (L i n) a) := by
  refine ⟨fun i => Compression.strict_shift (r.strict i) a,fun i x => r.core i (x-a),?_⟩
  intro h
  simp only [Persistent,Set.mem_ofPred_eq,shift_sum]
  rw [r.orders]
  refine ⟨fun g => ⟨g.1,fun z => g.2 _⟩,fun g => ⟨g.1,?_⟩⟩
  intro z
  have p := g.2 (z+h • a)
  rw [add_sub_cancel_right] at p
  exact p

theorem branch_evidence (r : Compression.Bundle C X L) (i : I) :
    ∃ Y, Evidence C Y (L i) := by
  let Y := fun h => ∀ z, z ∈ Persistent (L i) h ↔ z ∈ Sums C h
  refine ⟨Y,?_,r.core i,fun _ _ => Iff.rfl⟩
  intro n j h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact fun _ u => u
  | succ k ih => exact fun z u => ih (by omega) ((r.strict i (n+k)).1 u)

theorem one (r : Compression.Bundle C X L) (i : I) : X 1 := by
  apply (r.orders _).mpr
  exact ⟨by omega,fun z => ⟨fun p => sum_one.mpr ((r.core i _).mpr
    (fun n => sum_one.mp (p i n))),fun p j n => sum_one.mpr
    ((r.core j _).mp (sum_one.mp p) n)⟩⟩

theorem bad (r : Compression.Bundle C X L) (hp : 0 < h) (fail : ¬ X h) :
    ∃ x, x ∉ Sums C h ∧ ∀ i, x ∈ Persistent (L i) h := by
  apply Classical.byContradiction
  intro no
  apply fail
  apply (r.orders _).mpr
  exact ⟨hp,fun z => ⟨fun p => Classical.byContradiction (fun u => no ⟨z,u,p⟩),
    fun p i n => sum_mono p (fun a v => (r.core i a).mp v n)⟩⟩

theorem initial (r : Compression.Bundle C X L) (c : Cutoff C e N) : InitialTail X N := by
  intro i j cap le
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => exact id
  | succ d ih =>
    intro s
    apply ih (by omega)
    apply (r.orders (i+d)).mpr
    refine ⟨by have := c.large; omega,fun z => ⟨?_,
      fun p a n => sum_mono p (fun y v => (r.core a y).mp v n)⟩⟩
    intro p
    apply c.recover _ (by omega)
    intro y u
    apply (((r.orders _).mp s).2 _).mp
    exact fun a n => sum_add (h:=i+d) (k:=1) (p a n) (sum_one.mpr ((r.core a _).mp u n))

end

section
variable {G : Type u} [AddCommGroup G] {C : Set G} {X Y : Nat → Prop} {e N : Nat}
  {b : G} {I : Set (Set G)} {L : I → Nat → Set G} {A T : Nat → Set G}

structure Narrow (C : Set G) (e N : Nat) (b : G) (X : Nat → Prop)
    (A T : Nat → Set G) : Prop where
  col : Column C e N b X T
  upper : ∀ h, Later X N h → T h ⊆ Persistent A h
  keep : ∀ h, 0 < h → ∀ x ∈ Persistent A h, x ∈ Sums C N →
    x ∈ T h ∧ Admissible T e h x
  filler : ∀ h, 0 < h → h ≤ N → ¬ Later X N h → b ∈ T h ∧ Admissible T e h b

theorem narrow (a : Evidence C Y A) (z : 0 ∈ C) (m : Modulus G e) (ep : 0 < e)
    (c : Cutoff C e N) (sat : Saturated C e N) (eb : e • b = 0) (good : X 1) :
    ∃ T, Narrow C e N b X A T := by
  obtain ⟨q,r⟩ := a.residues m
  let D := Compression.Image e (A q)
  let Z := Alphabet C e N b
  let T := fun h => {x | x ∈ Compress A Z N X h ∧ (X N → x ∈ Span (C ∪ D))}
  have cn : 1 ≤ N := by have := c.large; omega
  have sub : C ⊆ Z := fun _ p => .inl (.inl (pad_zero z (sum_one.mpr p) cn))
  have zero : 0 ∈ Z := sub z
  have de : D ⊆ multiples G e := Compression.image_subset _ _
  have dz : D ⊆ Sums Z e := fun _ p =>
    pad_zero zero (sum_one.mpr (.inl (.inr (de p)))) ep
  have dp : D ⊆ Persistent A e := by
    rintro _ ⟨u,w,rfl⟩
    exact r u w
  have stable : Span (C ∪ D) ⊆ T N := by
    intro x p
    refine ⟨⟨sat _ de Z sub dz p,fun _ j => ?_⟩,fun _ => p⟩
    exact sat _ de (A j) (fun _ u => (a.core _).mp u j) (fun _ v => dp v j) p
  have ordinary : ∀ h, Sums C h ⊆ T h :=
    fun h _ s => ⟨⟨sum_mono s sub,fun _ => a.lift s⟩,
      fun _ => ⟨h,sum_mono s Set.subset_union_left⟩⟩
  have core : T 1 = C := by
    apply Set.ext
    intro x
    refine ⟨fun p => (a.core x).mpr ?_,fun u => ordinary 1 (sum_one.mpr u)⟩
    intro n
    exact sum_one.mp (p.1.2 ⟨1,Nat.le_refl _,cn,good⟩ n)
  have tr : ∀ x ∈ A q, e • x ∈ T e := by
    intro x p
    have d : e • x ∈ D := ⟨x,p,rfl⟩
    exact ⟨⟨dz d,fun _ => dp d⟩,fun _ => letter (.inr d)⟩
  refine ⟨T,⟨?_,core,fun _ _ _ t => t.1.1,?_,?_⟩,
    fun _ l _ p => p.1.2 l,?_,?_⟩
  · intro x
    exact ⟨fun p => sum_zero.mp p.1.1,fun eq => ordinary _ (sum_zero.mpr eq)⟩
  · intro i j x y _ p v
    exact ⟨compressed_plus p.1 v.1,fun g => span_add (p.2 g) (v.2 g)⟩
  · intro g x p y v
    exact stable (span_add (p.2 g) (v.2 g))
  · intro h hp x u v
    have xZ : x ∈ Z := .inl (.inl v)
    exact ⟨⟨⟨pad_zero zero (sum_one.mpr xZ) hp,fun _ => u⟩,
      fun _ => ⟨N,sum_mono v Set.subset_union_left⟩⟩,scalar_sum tr (u q)⟩
  · intro h hp hn no
    refine ⟨⟨⟨pad_zero zero (sum_one.mpr (.inr rfl)) hp,
      fun w => False.elim (no w)⟩,?_⟩,?_⟩
    · intro g
      exact False.elim (no ⟨N,hn,Nat.le_refl _,g⟩)
    · unfold Admissible
      rw [eb]
      have tz : 0 ∈ T e := ordinary e (pad_zero z (sums_zero _) (by omega))
      exact pad_zero ⟨tz,⟨0,nsmul_zero _⟩⟩ (sums_zero _) (by omega)

theorem necessary (r : Compression.Bundle C X L) (i : I)
    (z : 0 ∈ C) (m : Modulus G e) (ep : 0 < e) (c : Cutoff C e N)
    (sat : Saturated C e N) (eb : e • b = 0) (out : b ∉ Sums C N) :
    ∃ V : I → Nat → Set G, Test C e N b X V := by
  have each : ∀ j, ∃ T, Narrow C e N b X (L j) T := by
    intro j
    obtain ⟨_,a⟩ := branch_evidence r j
    exact narrow a z m ep c sat eb (one r i)
  let V := fun j => (each j).choose
  have v : ∀ j, Narrow C e N b X (L j) (V j) := fun j => (each j).choose_spec
  refine ⟨V,fun j => (v j).col,?_,?_⟩
  · intro h _ hn g x p
    exact (((r.orders h).mp g).2 x).mp
      (fun j => (v j).upper h ⟨h,Nat.le_refl _,hn,g⟩ (p j))
  · intro h pos hn fail
    by_cases l : Later X N h
    · obtain ⟨x,no,p⟩ := bad r pos fail
      obtain ⟨k,hk,kn,g⟩ := l
      have u : x ∈ Sums C k := (((r.orders k).mp g).2 x).mp
        (fun j n => pad_zero ((r.core j _).mp z n) (p j n) hk)
      exact ⟨x,no,fun j => (v j).keep h pos _ (p j) (pad_zero z u kn)⟩
    · exact ⟨b,fun s => out (pad_zero z s hn),fun j => (v j).filler h pos hn l⟩

end

section
variable {G : Type u} [AddCommGroup G] {T : Nat → Set G} {C : Set G}
  {e N h k : Nat} {b x : G} {X : Nat → Prop} {w : Nat → G}

/- After the prefix, keep the final row at every remaining successful
order. A failure in the tail permits arbitrary subsequent enlargements. -/
open Classical in
noncomputable def Extend (T : Nat → Set G) (N : Nat) (X : Nat → Prop)
    (w : Nat → G) (h : Nat) : Set G :=
  if h ≤ N then T h
  else if X h then T N
  else Sums (T N ∪ w '' upto h) h

theorem start (hN : h ≤ N) : Extend T N X w h = T h := by
  rw [Extend,ite_eq_left hN]

theorem steady (hN : N < h) (g : X h) : Extend T N X w h = T N := by
  rw [Extend,ite_eq_right (by omega),ite_eq_left g]

theorem enlarge (hN : N < h) (g : ¬ X h) :
    Extend T N X w h = Sums (T N ∪ w '' upto h) h := by
  rw [Extend,ite_eq_right (by omega),ite_eq_right g]

theorem Column.bound (p : Column C e N b X T) (z : 0 ∈ C)
    (hk : h ≤ k) (r : x ∈ Extend T N X w h) :
    x ∈ Sums (T N ∪ w '' upto k) h := by
  have o : 0 ∈ T N ∪ w '' upto k := .inl (p.sums (Nat.le_refl _)
    (pad_zero z (sums_zero _) (Nat.zero_le _)))
  by_cases hN : h ≤ N
  · rw [start hN] at r
    by_cases v : h = 0
    · subst h
      exact sum_zero.mpr ((p.base _).mp r)
    · exact pad_zero o (sum_one.mpr (.inl (p.raise z hN r))) (by omega)
  · by_cases a : X h
    · rw [steady (by omega) a] at r
      exact pad_zero o (sum_one.mpr (.inl r)) (by omega)
    · rw [enlarge (by omega) a] at r
      apply sum_mono r
      rintro y (u | ⟨j,s,rfl⟩)
      · exact .inl u
      · exact .inr ⟨j,Nat.le_trans s hk,rfl⟩

theorem Column.ready (p : Column C e N b X T) (z : 0 ∈ C) (tail : InitialTail X N)
    (hk : h ≤ k) (good : X k) (r : x ∈ Extend T N X w h) : x ∈ T N := by
  by_cases le : h ≤ N
  · rw [start le] at r
    exact p.raise z le r
  · rwa [steady (by omega) (tail h k (by omega) hk good)] at r

theorem Column.extend (p : Column C e N b X T) (c : Cutoff C e N)
    (z : 0 ∈ C) (f : C.Finite) (m : Modulus G e) (tail : InitialTail X N) (w : Nat → G) :
    Table (Extend T N X w) := by
  have one : 1 ≤ N := by have := c.large; omega
  have sub : ∀ i, i ≤ N → (T i).Finite := fun i cap =>
    (sums_finite (alphabet_finite m f N b) i).subset (p.bounded i cap)
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    by_cases hN : h ≤ N
    · rw [start hN]; exact sub h hN
    · by_cases a : X h
      · rw [steady (by omega) a]; exact sub N (Nat.le_refl _)
      · rw [enlarge (by omega) a]
        exact sums_finite ((sub N (Nat.le_refl _)).union ((upto_fin h).image w)) h
  · intro x
    rw [start (Nat.zero_le _)]
    exact p.base _
  · rw [start one,p.first]
    exact z
  · intro i j x y u v
    by_cases a : i+j ≤ N
    · rw [start a]
      rw [start (by omega)] at u
      rw [start (by omega)] at v
      exact p.plus _ _ _ _ a u v
    · by_cases g : X (i+j)
      · rw [steady (by omega) g]
        exact p.stable (tail N _ (Nat.le_refl _) (by omega) g)
          _ (p.ready z tail (by omega) g u) _ (p.ready z tail (by omega) g v)
      · rw [enlarge (by omega) g]
        exact sum_add (p.bound z (by omega) u) (p.bound z (by omega) v)

end

section
variable {G : Type u} [AddCommGroup G] {C : Set G} {X : Nat → Prop}
  {e N h : Nat} {b x : G} {I : Set (Set G)} {V : I → Nat → Set G}

/-- All branches have the same prescribed core and use the same witness
for each unsuccessful order. -/
structure Joint (C : Set G) (e : Nat) (X : Nat → Prop)
    {I : Set (Set G)} (V : I → Nat → Set G) : Prop where
  tab : ∀ i, Table (V i)
  first : ∀ i, V i 1 = C
  yes : ∀ h, 0 < h → X h → ∀ x, (∀ i, x ∈ V i h) → x ∈ Sums C h
  no : ∀ h, 0 < h → ¬ X h → ∃ x, x ∉ Sums C h ∧
    ∀ i, x ∈ V i h ∧ Admissible (V i) e h x

theorem Test.extend [Infinite G] (p : Test C e N b X V) (c : Cutoff C e N)
    (z : 0 ∈ C) (f : C.Finite) (m : Modulus G e) (tail : InitialTail X N) :
    ∃ U : I → Nat → Set G, Joint C e X U := by
  let w := fun h => (kernel_spare m f h).choose
  have g : ∀ h, e • w h = 0 ∧ w h ∉ Sums C h := fun h => (kernel_spare m f h).choose_spec
  let U := fun i => Extend (V i) N X w
  have t : ∀ i, Table (U i) := fun i => (p.col i).extend c z f m tail w
  have one : 1 ≤ N := by have := c.large; omega
  refine ⟨U,t,fun i => (start one).trans (p.col i).first,?_,?_⟩
  · intro h hp good x a
    by_cases cap : h ≤ N
    · apply p.yes h hp cap good x
      intro i
      have v : x ∈ Extend (V i) N X w h := a i
      rwa [start cap] at v
    · have gn := tail N h (Nat.le_refl _) (by omega) good
      apply pad_zero z _ (show N ≤ h by omega)
      apply p.yes N one (Nat.le_refl _) gn x
      intro i
      have v : x ∈ Extend (V i) N X w h := a i
      rwa [steady (by omega) good] at v
  · intro h hp bad
    by_cases cap : h ≤ N
    · obtain ⟨y,u,r⟩ := p.no h hp cap bad
      refine ⟨y,u,?_⟩
      intro i
      unfold Admissible U
      rw [start cap,start c.enough]
      exact r i
    · refine ⟨w h,(g h).2,?_⟩
      intro i
      constructor
      · unfold U
        rw [enlarge (by omega) bad]
        have zero : 0 ∈ V i N := (p.col i).sums (Nat.le_refl _)
          (pad_zero z (sums_zero _) (Nat.zero_le _))
        exact pad_zero (.inl zero) (sum_one.mpr (.inr ⟨h,Nat.le_refl _,rfl⟩)) hp
      · have u := admissible_zero (t i) e h
        unfold Admissible at u ⊢
        rw [(g h).1]
        rwa [nsmul_zero] at u

theorem Joint.realize [Infinite G] (p : Joint C e X V) (m : Modulus G e)
    (none : ¬ X 0) (one : X 1) :
    ∃ L : I → Nat → Set G, Compression.Bundle C X L := by
  have labels : ∀ h, ∃ z, (0 < h → ¬ X h → z ∉ Sums C h) ∧
      ∀ i, z ∈ V i h ∧ Admissible (V i) e h z := by
    intro h
    by_cases u : 0 < h ∧ ¬ X h
    · obtain ⟨z,o,r⟩ := p.no h u.1 u.2
      exact ⟨z,fun _ _ => o,r⟩
    · exact ⟨0,fun a b => False.elim (u ⟨a,b⟩),
        fun i => ⟨(p.tab i).neutral _,admissible_zero (p.tab i) _ _⟩⟩
  let w := fun h => (labels h).choose
  have each : ∀ i : I, ∃ A, Strict A ∧ (∀ z, z ∈ C ↔ ∀ n, z ∈ A n) ∧
      (∀ h, 2 ≤ h → w h ∈ Persistent A h) ∧ (∀ h, Persistent A h ⊆ V i h) := by
    intro i
    have s : ∀ h, w h ∈ V i h ∧ Admissible (V i) e h (w h) :=
      fun h => (labels h).choose_spec.2 i
    obtain ⟨F,P,c⟩ := choose_modular m (p.tab i) s
    refine ⟨Tail (V i 1) P,c.strict (p.tab i),?_,fun _ le => c.lower le,
      fun _ _ u => c.upper (p.tab i) u⟩
    intro z
    rw [← p.first i]
    exact ⟨fun u _ => .inl u,fun v => c.upper (p.tab i) (fun q => sum_one.mpr (v q))⟩
  let L := fun i => (each i).choose
  refine ⟨L,fun i => (each i).choose_spec.1,fun i => (each i).choose_spec.2.1,?_⟩
  intro h
  constructor
  · intro good
    have hp : 0 < h := by
      by_cases hz : h=0
      · subst h
        exact False.elim (none good)
      · omega
    exact ⟨hp,fun x => ⟨fun u => p.yes h hp good x
      (fun i => (each i).choose_spec.2.2.2 h (u i)),
      fun u i n => sum_mono u (fun y v => ((each i).choose_spec.2.1 y).mp v n)⟩⟩
  · rintro ⟨hp,g⟩
    apply Classical.byContradiction
    intro bad
    have le : 2 ≤ h := by
      by_cases h1 : h=1
      · subst h
        exact False.elim (bad one)
      · omega
    exact (labels h).choose_spec.1 hp bad
      ((g (w h)).mp (fun i => (each i).choose_spec.2.2.1 h le))

end

section
variable {G : Type u} [AddCommGroup G] {C : Set G} {X Y : Nat → Prop} {e N : Nat}
  {b : G} {I : Set (Set G)} {V U : I → Nat → Set G}

theorem Test.congr (p : Test C e N b X V) (c : Cutoff C e N)
    (eq : ∀ i h, h ≤ N → V i h = U i h) (xy : ∀ h, h ≤ N → (X h ↔ Y h)) :
    Test C e N b Y U := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have a := p.col i
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [← eq i 0 (Nat.zero_le _)]
      exact a.base
    · rw [← eq i 1 (by have := c.large; omega)]
      exact a.first
    · intro h hn
      rw [← eq i h hn]
      exact a.bounded h hn
    · intro j k x y cap
      rw [← eq i _ (show j ≤ N by omega),← eq i _ (show k ≤ N by omega),← eq i _ cap]
      exact a.plus j k x y cap
    · rw [← xy N (Nat.le_refl _),← eq i _ (Nat.le_refl _)]
      exact a.stable
  · intro h hp hn good x u
    apply p.yes h hp hn ((xy h hn).mpr good) x
    intro i
    rw [eq i h hn]
    exact u i
  · intro h hp hn bad
    obtain ⟨x,r,t⟩ := p.no h hp hn (fun g => bad ((xy h hn).mp g))
    refine ⟨x,r,?_⟩
    intro i
    unfold Admissible
    rw [← eq i h hn,← eq i _ c.enough]
    exact t i

/-- The branch labels form a nonempty subcollection of the power set of E.
All labels together, and all their table entries, have finite code spaces. -/
def Labels (G : Type u) [AddCommGroup G] (e : Nat) : Set (Set (Set G)) :=
  (multiples G e).powerset.powerset

def Records (C : Set G) (e N : Nat) (b : G) : Set (Set (Set G × Nat × G)) :=
  Set.powerset (Mix Prod.mk (multiples G e).powerset
    (Mix Prod.mk (upto N) (Sums (Alphabet C e N b) N)))

def Read (I : Set (Set G)) (W : Set (Set G × Nat × G)) (i : I) (h : Nat) :=
  {x | (i.val,h,x) ∈ W}

def Multi (C : Set G) (e N : Nat) (b : G) : Set (Set Nat) :=
  {Y | Y ⊆ upto N ∧ ∃ I ∈ Labels G e, I.Nonempty ∧ ∃ W ∈ Records C e N b,
    Test C e N b (fun h => h ∈ Y) (Read I W)}

theorem labels_finite (m : Modulus G e) : (Labels G e).Finite :=
  m.finite.powerset.powerset

theorem records_finite (m : Modulus G e) (f : C.Finite) (N : Nat) (b : G) :
    (Records C e N b).Finite :=
  (finite_mix Prod.mk m.finite.powerset
    (finite_mix Prod.mk (upto_fin N) (sums_finite (alphabet_finite m f N b) N))).powerset

theorem multi_finite (C : Set G) (e N : Nat) (b : G) : (Multi C e N b).Finite :=
  (upto_fin N).powerset.subset (fun _ p => p.1)

theorem multi_iff (c : Cutoff C e N) (z : 0 ∈ C) (b : G) (Y : Set Nat) :
    Y ∩ upto N ∈ Multi C e N b ↔
    ∃ I ∈ Labels G e, I.Nonempty ∧ ∃ V : I → Nat → Set G,
      Test C e N b (fun h => h ∈ Y) V := by
  constructor
  · rintro ⟨_,I,r,s,W,_,p⟩
    exact ⟨I,r,s,Read I W,p.congr c (fun _ _ _ => rfl)
      (fun _ u => ⟨And.left,fun t => ⟨t,u⟩⟩)⟩
  · rintro ⟨I,r,s,V,p⟩
    let W : Set (Set G × Nat × G) :=
      {t | t.2.1 ≤ N ∧ ∃ i : I, i.val=t.1 ∧ t.2.2 ∈ V i t.2.1}
    have eq : ∀ i h, h ≤ N → V i h = Read I W i h := by
      intro i h cap
      apply Set.ext
      intro x
      refine ⟨fun u => ⟨cap,i,rfl,u⟩,?_⟩
      rintro ⟨_,j,t,u⟩
      have g : j=i := Subtype.ext t
      exact g ▸ u
    refine ⟨Set.inter_subset_right,I,r,s,W,?_,
      p.congr c eq (fun _ u => ⟨fun t => ⟨t,u⟩,And.left⟩)⟩
    have az : 0 ∈ Alphabet C e N b := .inl (.inl (pad_zero z (sums_zero _) (by omega)))
    change W ⊆ Mix Prod.mk (multiples G e).powerset
      (Mix Prod.mk (upto N) (Sums (Alphabet C e N b) N))
    rintro ⟨D,h,x⟩ ⟨cap,i,di,t⟩
    change i.val = D at di
    subst D
    exact ⟨_,r i.property,_,⟨h,cap,x,pad_zero az ((p.col i).bounded h cap t) cap,rfl⟩,rfl⟩

end

section
variable {G : Type u} [AddCommGroup G] {C : Set G} {e N : Nat}
  {a b : G} {Q : Type v}

theorem positive_case [Infinite G] (f : C.Finite) (aC : a ∈ C) (m : Modulus G e) (ep : 0 < e)
    (c : Cutoff (Shift C (-a)) e N) (sat : Saturated (Shift C (-a)) e N)
    (eb : e • b = 0) (out : b ∉ Sums (Shift C (-a)) N)
    (inf : General.InfiniteType Q) (Y : Set Nat) :
    General.InFamily Q (additive G) (fun z => z ∈ C) (fun h => h ∈ Y) ↔
    0 ∉ Y ∧ 1 ∈ Y ∧ InitialTail (fun h => h ∈ Y) N ∧
      Y ∩ upto N ∈ Multi (Shift C (-a)) e N b := by
  rw [multi_iff c (center aC) b Y]
  constructor
  · intro p
    obtain ⟨I,L,u,v⟩ := Compression.to_bundle f ⟨a,aC⟩ m inf p
    obtain ⟨D,t⟩ := u.some
    have r := shifted v (-a)
    have small : I ∈ Labels G e := fun B p => (u.bounds B p).2
    exact ⟨fun y => Nat.lt_irrefl 0 (((r.orders 0).mp y).1),
      one r ⟨D,t⟩,initial r c,I,small,u.some,
      necessary r ⟨D,t⟩ (center aC) m ep c sat eb out⟩
  · rintro ⟨zero,one,tail,I,_,⟨D,d⟩,V,p⟩
    obtain ⟨U,t⟩ := p.extend c (center aC) (shift_finite f _) m tail
    obtain ⟨L,r⟩ := t.realize m zero one
    have v := shifted r a
    rw [undo] at v
    exact v.indexed f ⟨D,d⟩ inf

/-- Pick the finite list of admissible patterns appropriate to this group. -/
def Allowed (C : Set G) (e N : Nat) (b : G) :=
  if e=0 then Patterns C e N b else Multi C e N b

theorem allowed_finite (C : Set G) (e N : Nat) (b : G) : (Allowed C e N b).Finite := by
  unfold Allowed
  split
  · exact patterns_finite _ _ _ _
  · exact multi_finite _ _ _ _

theorem full_iff [Infinite G] (f : C.Finite) (aC : a ∈ C) (m : Modulus G e)
    (c : Cutoff (Shift C (-a)) e N) (sat : 0 < e → Saturated (Shift C (-a)) e N)
    (eb : e • b = 0) (out : b ∉ Sums (Shift C (-a)) N)
    (inf : General.InfiniteType Q) (Y : Set Nat) :
    General.InFamily Q (additive G) (fun z => z ∈ C) (fun h => h ∈ Y) ↔
    0 ∉ Y ∧ 1 ∈ Y ∧ InitialTail (fun h => h ∈ Y) N ∧
      Y ∩ upto N ∈ Allowed (Shift C (-a)) e N b := by
  unfold Allowed
  split
  next hz =>
    subst e
    have s : (multiples G 0 \ Compression.Image 0 C).Subsingleton := by
      rintro _ ⟨⟨x,rfl⟩,_⟩ _ ⟨⟨y,rfl⟩,_⟩
      exact (zero_nsmul x).trans (zero_nsmul y).symm
    rw [Compression.one_missing f ⟨a,aC⟩ inf m s,pattern_iff c (center aC) b Y]
    exact prescribed_iff f aC m c eb out
  next hz =>
    exact positive_case f aC m (by omega) c (sat (by omega)) eb out inf Y

/-- For every fixed nonempty finite core in every infinite abelian group
there are a uniform cutoff and finite table tests for Problem 2. The
parameters are independent of the infinite index set and target spectrum. -/
theorem finite_indexed [Infinite G] (f : C.Finite) (nonempty : C.Nonempty) :
    ∃ a ∈ C, ∃ e N : Nat, ∃ b : G,
      Modulus G e ∧ Cutoff (Shift C (-a)) e N ∧
      (0 < e → Saturated (Shift C (-a)) e N) ∧ e • b = 0 ∧
      b ∉ Sums (Shift C (-a)) N ∧ (Codes (Shift C (-a)) e N b).Finite ∧
      (Labels G e).Finite ∧ (Records (Shift C (-a)) e N b).Finite ∧
      (Allowed (Shift C (-a)) e N b).Finite ∧
      ∀ Q : Type v, General.InfiniteType Q → ∀ Y : Set Nat,
        General.InFamily Q (additive G) (fun z => z ∈ C) (fun h => h ∈ Y) ↔
        0 ∉ Y ∧ 1 ∈ Y ∧ InitialTail (fun h => h ∈ Y) N ∧
        Y ∩ upto N ∈ Allowed (Shift C (-a)) e N b := by
  obtain ⟨a,r⟩ := nonempty
  obtain ⟨e,m⟩ := modulus_exists G
  have sf := shift_finite f (-a)
  have bound : ∃ N, Cutoff (Shift C (-a)) e N ∧
      (0 < e → Saturated (Shift C (-a)) e N) := by
    by_cases h : 0 < e
    · obtain ⟨N,c,s⟩ := saturation_exists m h sf (center r)
      exact ⟨N,c,fun _ => s⟩
    · obtain ⟨N,c⟩ := cutoff_exists sf (center r) e
      exact ⟨N,c,fun p => False.elim (h p)⟩
  obtain ⟨N,c,s⟩ := bound
  obtain ⟨b,g,u⟩ := kernel_spare m sf N
  exact ⟨a,r,e,N,b,m,c,s,g,u,codes_finite m sf _ _,labels_finite m,
    records_finite m sf _ _,allowed_finite _ _ _ _,
    fun _ i Y => full_iff f r m c s g u i Y⟩

end

#print axioms finite_indexed
#print axioms full_iff
#print axioms positive_case
#print axioms saturation_exists
#print axioms multi_iff
#print axioms Joint.realize
#print axioms Test.extend
#print axioms necessary

end Indexed
end AbelianSpectra
