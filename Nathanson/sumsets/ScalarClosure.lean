import ExactRows
import ChainCompression
import OriginalFormulation
import Mathlib.Data.Set.Countable

/-!
# Least simultaneous intersection under prescribed sums

For each h, U h is a finite set of values required as h-term sums.
No additivity is assumed. Finitely many choices D in the finite
subgroup eG determine all unavoidable values, in all orders at once.
-/
set_option autoImplicit false
namespace AbelianSpectra.Scalar
universe u v w
variable {G : Type u} [AddCommGroup G] {Q : Type v}
  {U : Nat → Set G} {e h k : Nat} {D : Set G} {x y : G} {A : Q → Set G}

structure Input (U : Nat → Set G) : Prop where
  finite : ∀ h, (U h).Finite
  zero : ∀ x ∈ U 0, x=0

def Fits (e : Nat) (U : Nat → Set G) (D : Set G) : Prop :=
  D ⊆ multiples G e ∧ ∀ h, ∀ x ∈ U h, e • x ∈ Sums D h

/-- Additive closure of (h,x) for x ∈ U h and (e,d) for d ∈ D. -/
inductive Gen (U : Nat → Set G) (e : Nat) (D : Set G) : Nat → G → Prop
| zero : Gen U e D 0 0
| given {h : Nat} {x : G} : x ∈ U h → Gen U e D h x
| scalar {x : G} : x ∈ D → Gen U e D e x
| add {h k : Nat} {x y : G} : Gen U e D h x → Gen U e D k y → Gen U e D (h+k) (x+y)

def Rows (e : Nat) (U : Nat → Set G) (D : Set G) (h : Nat) : Set G :=
  {x | Gen U e D h x}

def Forced (e : Nat) (U : Nat → Set G) (h : Nat) : Set G :=
  {x | ∀ D, Fits e U D → Gen U e D h x}

def Common (A : Q → Set G) (h : Nat) : Set G := {x | ∀ q, x ∈ Sums (A q) h}

def Meets (A : Q → Set G) (U : Nat → Set G) : Prop := ∀ h, U h ⊆ Common A h

theorem not_one [Infinite G] (m : Modulus G e) : e ≠ 1 := by
  rintro rfl
  exact Set.infinite_univ (m.finite.subset fun x _ => ⟨x,one_nsmul x⟩)

theorem maximal (e : Nat) (p : Input U) : Fits e U (multiples G e) := by
  refine ⟨fun _ z => z,?_⟩
  intro h x a
  cases h with
  | zero => rw [p.zero _ a,nsmul_zero]; exact sums_zero _
  | succ h =>
    have n : 0 ∈ multiples G e := ⟨0,nsmul_zero e⟩
    exact pad_zero n (sum_one.mpr ⟨x,rfl⟩) (Nat.succ_pos _)

theorem scalar_zero {x : G} (s : x ∈ multiples G 0) : x = 0 := by
  obtain ⟨y,rfl⟩ := s
  exact zero_nsmul y

theorem Gen.bound (s : Gen U e D h x) (d : D ⊆ multiples G e) (p : Input U)
    {Z : Set G} (n : 0 ∈ Z) (a : D ⊆ Z) (b : ∀ i, i ≤ h → U i ⊆ Z) :
    x ∈ Sums Z h := by
  induction s with
  | zero => exact sums_zero _
  | @given h x r =>
    by_cases w : 0<h
    · exact pad_zero n (sum_one.mpr (b h le_rfl r)) w
    rw [show h=0 by omega] at r ⊢
    exact sum_zero.mpr (p.zero x r)
  | @scalar x r =>
    by_cases w : 0<e
    · exact pad_zero n (sum_one.mpr (a r)) w
    have g := d r
    rw [show e=0 by omega] at g ⊢
    exact sum_zero.mpr (scalar_zero g)
  | @add i j x y _ _ ih jh =>
    exact sum_add (ih fun k l => b k (by omega)) (jh fun k l => b k (by omega))

theorem Gen.table (m : Modulus G e) (p : Input U) (d : D ⊆ multiples G e) :
    Exact.Table (Rows e U D) := by
  let Z (h : Nat) := {(0:G)} ∪ D ∪ ⋃ i ∈ upto h, U i
  have finite (h : Nat) : (Z h).Finite :=
    ((Set.finite_singleton _).union (m.finite.subset d)).union
      ((upto_fin h).biUnion (fun i _ => p.finite i))
  have sub (h : Nat) : Rows e U D h ⊆ Sums (Z h) h := by
    intro x s
    exact Gen.bound s d p (.inl (.inl rfl)) (fun _ r => .inl (.inr r))
      (fun i l _ r => .inr (Set.mem_biUnion (show i ∈ upto h from l) r))
  exact ⟨fun h => (sums_finite (finite h) h).subset (sub h),
    fun x => ⟨fun s => sum_zero.mp (sub 0 s),fun a => a.symm ▸ Gen.zero⟩,
    fun _ _ _ _ r s => Gen.add r s⟩

theorem Gen.scalar_test (s : Gen U e D h x) (d : Fits e U D) : e • x ∈ Sums D h := by
  induction s with
  | zero => rw [nsmul_zero]; exact sums_zero _
  | given r => exact d.2 _ _ r
  | scalar r => exact sum_repeat e r
  | add _ _ i j => rw [nsmul_add]; exact sum_add i j

theorem ready (m : Modulus G e) (p : Input U) (f : Fits e U D) (d : D.Nonempty) :
    Exact.Ready (Rows e U D) e := by
  have inc : D ⊆ Rows e U D e ∩ multiples G e := fun _ r => ⟨Gen.scalar r,f.1 r⟩
  exact ⟨Gen.table m p f.1,d.mono inc,fun _ _ s => sum_mono (Gen.scalar_test s f) inc⟩

theorem Gen.low (s : Gen U e D h x) (p : Input U) (f : Fits e U D) (m : e≠1)
    (a : h≤1) : (h=0 ∧ x=0) ∨ (h=1 ∧ x∈U 1) := by
  induction s with
  | zero => exact .inl ⟨rfl,rfl⟩
  | @given h x r =>
    rcases show h=0 ∨ h=1 by omega with rfl|rfl
    · exact .inl ⟨rfl,p.zero _ r⟩
    exact .inr ⟨rfl,r⟩
  | scalar r =>
    have q := f.1 r
    have v : e=0 := by omega
    rw [v] at q
    exact .inl ⟨v,scalar_zero q⟩
  | @add i j x y _ _ ih jh =>
    rcases ih (by omega) with ⟨rfl,rfl⟩|⟨rfl,g⟩ <;>
      rcases jh (by omega) with ⟨rfl,rfl⟩|⟨rfl,b⟩
    · exact .inl ⟨rfl,zero_add _⟩
    · exact .inr ⟨rfl,by rwa [zero_add]⟩
    · exact .inr ⟨rfl,by rwa [add_zero]⟩
    · omega

theorem first [Infinite G] (m : Modulus G e) (p : Input U) (f : Fits e U D) :
    Rows e U D 1 = U 1 := by
  exact Set.ext fun _ => ⟨fun s => ((Gen.low s p f (not_one m) le_rfl).resolve_left
    (fun g => Nat.succ_ne_zero _ g.1)).2,Gen.given⟩

theorem Gen.in_set (s : Gen U e D h x) {B : Set G}
    (u : ∀ k, U k ⊆ Sums B k) (d : D ⊆ Sums B e) : x ∈ Sums B h := by
  induction s with
  | zero => exact sums_zero _
  | given r => exact u _ r
  | scalar r => exact d r
  | add _ _ i j => exact sum_add i j

theorem image_fits (e : Nat) (r : Meets A U) (q : Q) : Fits e U (Compression.Image e (A q)) := by
  refine ⟨Compression.image_subset _ _,fun h x t => ?_⟩
  exact sum_mono (scalar_sum (V:=Compression.Image e (A q))
    (fun z v => ⟨z,v,rfl⟩) (r h t q)) (fun _ u => u.1)

theorem image_inside (e : Nat) (r : Meets A U) (q : Q) :
    Rows e U (Compression.Image e (A q)) h ⊆ Sums (A q) h := by
  intro x s
  exact Gen.in_set s (fun k _ u => r k u q) (by
    rintro _ ⟨y,t,rfl⟩
    exact sum_repeat _ t)

theorem forced_lower (e : Nat) (r : Meets A U) (h : Nat) :
    Forced e U h ⊆ Common A h :=
  fun _ p q => image_inside e r q (p _ (image_fits e r q))

theorem given_forced (e : Nat) (h : Nat) : U h ⊆ Forced e U h :=
  fun _ r _ _ => Gen.given r

theorem branch [Infinite G] (m : Modulus G e) (p : Input U) (f : Fits e U D) :
    ∃ L : Nat → Set G, Common L = Rows e U D ∧ (D.Nonempty → Strict L) := by
  by_cases b : D.Nonempty
  · obtain ⟨L,s,a⟩ := (ready m p f b).realize m
    exact ⟨L,a,fun _ => s⟩
  have empty : D=∅ := Set.not_nonempty_iff_eq_empty.mp b
  subst D
  refine ⟨fun _ => ∅,?_,fun d => False.elim (b d)⟩
  funext h
  apply Set.ext
  intro z
  cases h with
  | zero =>
    rw [(Gen.table m p f.1).base z]
    exact ⟨fun r => sum_zero.mp (r 0),fun r _ => sum_zero.mpr r⟩
  | succ h =>
    exact ⟨fun r => False.elim (Exact.empty_sum (Nat.succ_pos _) (r 0)),
      fun r => False.elim (Exact.empty_sum (Nat.succ_pos _) (Gen.scalar_test r f))⟩

omit [AddCommGroup G] in
theorem strict_inj {L : Nat → Set G} (s : Strict L) : Function.Injective L := by
  have avoid {i j : Nat} (a : i<j) : L i ≠ L j := by
    obtain ⟨x,p,q⟩ := (s i).2
    have sub : L j ⊆ L (i+1) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
      induction k with
      | zero => exact fun _ t => t
      | succ k ih => exact fun _ r => ih (by omega) ((s _).1 r)
    intro t
    exact q (sub (t ▸ p))
  intro i j h
  rcases lt_trichotomy i j with a|a|a
  · exact False.elim (avoid a h)
  · exact a
  · exact False.elim (avoid a h.symm)

theorem small_surjection (Q : Type v) (I : Type w) [Infinite Q] [Countable I] [Nonempty I] :
    ∃ g : Q → I, Function.Surjective g := by
  obtain ⟨f,t⟩ := Countable.exists_injective_nat I
  exact ⟨_,Function.invFun_surjective ((Infinite.natEmbedding Q).injective.comp t)⟩

/-- All the forced rows can be achieved by one family, with infinite range. -/
theorem attain [Infinite G] (Q : Type v) [Infinite Q] (m : Modulus G e) (p : Input U) :
    ∃ A : Q → Set G, (Set.range A).Infinite ∧ Common A = Forced e U := by
  let I : Set (Set G) := {D | Fits e U D}
  let j : I := ⟨_,maximal e p⟩
  have fi : I.Finite := m.finite.powerset.subset (fun _ t => t.1)
  let : Finite I := fi.to_subtype
  let : Nonempty I := ⟨j⟩
  have pick (d : I) := branch m p d.property
  let L : I → Nat → Set G := fun d => (pick d).choose
  have eq (d : I) : Common (L d) = Rows e U d := (pick d).choose_spec.1
  have s : Strict (L j) := (pick j).choose_spec.2 ⟨_,⟨0,nsmul_zero _⟩⟩
  obtain ⟨g,surj⟩ := small_surjection Q (I × Nat)
  let A : Q → Set G := fun q => L (g q).1 (g q).2
  refine ⟨A,(Set.infinite_range_of_injective (strict_inj s)).mono ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨q,hq⟩ := surj (j,i)
    exact ⟨q,by simp only [A,hq]⟩
  funext k
  apply Set.ext
  intro x
  constructor
  · intro r D t
    let d : I := ⟨D,t⟩
    change x ∈ Rows e U d k
    rw [←eq d]
    intro i
    obtain ⟨q,hq⟩ := surj (d,i)
    simpa only [A,hq] using r q
  · intro a q
    have mem : x ∈ Common (L (g q).1) k := by
      rw [eq]
      exact a _ (g q).1.property
    exact mem (g q).2

theorem forced_first [Infinite G] (m : Modulus G e) (p : Input U) :
    Forced e U 1 = U 1 := by
  refine Set.Subset.antisymm ?_ (given_forced e 1)
  intro x u
  rw [←first m p (maximal e p)]
  exact u _ (maximal e p)

theorem forced_table (m : Modulus G e) (p : Input U) : Exact.Table (Forced e U) := by
  have f := Gen.table m p (maximal e p).1
  have s (h : Nat) : Forced e U h ⊆ Rows e U (multiples G e) h :=
    fun _ r => r _ (maximal e p)
  refine ⟨fun h => (f.finite h).subset (s h),fun x => ⟨fun u => (f.base x).mp (s _ u),?_⟩,
    fun _ _ _ _ a b D t => Gen.add (a D t) (b D t)⟩
  rintro rfl D _
  exact Gen.zero

/-- Exact persistent sumset tables for arbitrary infinite indexed families.
Tests include the case of empty intersection and of an empty member. -/
theorem indexed_rows [Infinite G] (Q : Type v) [Infinite Q]
    (m : Modulus G e) (p : Input U) :
    (∃ A : Q → Set G, (Set.range A).Infinite ∧ Common A = U) ↔ Forced e U = U := by
  constructor
  · rintro ⟨A,_,rfl⟩
    funext h
    exact Set.Subset.antisymm (forced_lower e (A:=A) (fun _ _ t => t) h)
      (given_forced e h)
  · intro r
    obtain ⟨A,t,a⟩ := attain Q m p
    exact ⟨A,t,a.trans r⟩

theorem idempotent [Infinite G] (m : Modulus G e) (p : Input U) :
    Forced e (Forced e U) = Forced e U := by
  have t := forced_table m p
  exact (indexed_rows Nat m ⟨t.finite,fun x => (t.base x).mp⟩).mp (attain Nat m p)

theorem monotone (e : Nat) {V : Nat → Set G} (g : ∀ h, U h ⊆ V h) (h : Nat) :
    Forced e U h ⊆ Forced e V h := by
  intro x b D d
  have r := b D ⟨d.1,fun h x a => d.2 h x (g h a)⟩
  clear b
  induction r with
  | zero => exact .zero
  | given a => exact .given (g _ a)
  | scalar a => exact .scalar a
  | add _ _ a b => exact .add a b

/-- Every decreasing witness contains one of the finitely many canonical
sets of sums. Conversely each nonempty admissible D gives a strict chain. -/
theorem chain_lower (m : Modulus G e) {L : Nat → Set G} (a : Meets L U)
    (dec : ∀ i j, i ≤ j → L j ⊆ L i) (n : ∀ q, (L q).Nonempty) :
    ∃ D, D.Nonempty ∧ Fits e U D ∧ ∀ h, Rows e U D h ⊆ Common L h := by
  obtain ⟨q,s⟩ := Exact.eventual m dec
  obtain ⟨z,g⟩ := n q
  refine ⟨Compression.Image e (L q),⟨_,z,g,rfl⟩,image_fits e a q,?_⟩
  intro h x t i
  apply Gen.in_set t (fun k _ v => a k v i)
  rintro _ ⟨y,b,rfl⟩
  exact s y b i

theorem attain_chain [Infinite G] (m : Modulus G e) (p : Input U) (f : Fits e U D)
    (d : D.Nonempty) : ∃ L : Nat → Set G, Strict L ∧ Common L = Rows e U D := by
  obtain ⟨L,r,t⟩ := branch m p f
  exact ⟨L,t d,r⟩

#print axioms forced_lower
#print axioms forced_first
#print axioms attain
#print axioms indexed_rows
#print axioms idempotent
#print axioms monotone
#print axioms chain_lower
#print axioms attain_chain
end AbelianSpectra.Scalar
