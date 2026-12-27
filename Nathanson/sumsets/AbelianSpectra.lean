import Stability
import IndexedSpectra
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

/-!
# Spectra with a nonempty finite core in every infinite abelian group

Main theorems: finite_core_spectra and finite_core_indexed.
There is no restriction on cardinality or torsion.
The necessary direction uses the uniform descent theorem in Stability.
The sufficient direction constructs a finite core adapted to any prescribed
finite or cofinite set of positive orders containing 1.

The constructions of a single missing order use the four-point pattern
and the d+1-coordinate pattern of Elias Badalov, Sumset intersection
spectra with a common core in every infinite abelian group, Sections 3-4,
DOI 10.6084/m9.figshare.35188537. This file treats nonempty finite
intersections and uses a finite isolation argument in a regular subgroup.
-/

set_option autoImplicit false
namespace AbelianSpectra
universe u v w
section

variable {G : Type u} [AddCommGroup G]

def Mix {U : Type u} {V : Type v} {W : Type w} (f : U → V → W) (A : Set U) (B : Set V) :
    Set W := {z | ∃ a ∈ A, ∃ b ∈ B, f a b = z}

theorem finite_mix {U : Type u} {V : Type v} {W : Type w} {A : Set U} {B : Set V}
    (f : U → V → W) (a : A.Finite) (b : B.Finite) : (Mix f A B).Finite := by
  induction A, a using Set.Finite.induction_on with
  | empty => simp [Mix]
  | @insert x A _ _ ih =>
    apply (ih.union (b.image (f x))).subset
    rintro z ⟨y,r,t,p,e⟩
    rcases r with r | r
    · subst y
      exact .inr ⟨t,p,e⟩
    · exact .inl ⟨y,r,t,p,e⟩

def multiples (G : Type u) [AddCommGroup G] (n : Nat) : Set G :=
  Set.range fun a : G => n • a

/-- Every scalar map with finite image vanishes identically. -/
def Regular (G : Type u) [AddCommGroup G] : Prop :=
  ∀ n, (multiples G n).Finite → ∀ a : G, n • a = 0

def Kernel (G : Type u) [AddCommGroup G] (e : Nat) : AddSubgroup G where
  carrier := {x | e • x = 0}
  add_mem' := by
    intro a b h k
    change e • a = 0 at h
    change e • b = 0 at k
    show e • (a+b) = 0
    rw [nsmul_add,h,k,add_zero]
  zero_mem' := nsmul_zero e
  neg_mem' := by
    intro a h
    change e • a = 0 at h
    show e • (-a) = 0
    rw [← zero_sub a,nsmul_sub,h,nsmul_zero,sub_zero]

theorem range_transfer {e n : Nat} (ef : (multiples G e).Finite)
    (nf : (multiples (Kernel G e) n).Finite) : (multiples G n).Finite := by
  let H := Kernel G e
  let r : G → G := fun z => by
    classical
    exact if a : z ∈ multiples G e then a.choose else 0
  have rep : ∀ z ∈ multiples G e, e • r z = z := by
    intro z a
    unfold r
    rw [dite_eq_left a]
    exact a.choose_spec
  apply (finite_mix (fun (a b : G) => a+b)
    (nf.image (fun t : H => (t:G))) (ef.image fun z => n • r z)).subset
  rintro _ ⟨x,rfl⟩
  have t : e • x ∈ multiples G e := ⟨x,rfl⟩
  let z := r (e • x)
  have d : e • (x-z) = 0 := by
    rw [nsmul_sub,show e • z = e • x from rep _ t,sub_self]
  let y : H := ⟨x-z,d⟩
  refine ⟨↑(n • y),⟨n • y,⟨y,rfl⟩,rfl⟩,n • z,⟨_,t,rfl⟩,?_⟩
  change n • (x-z) + n • z = n • x
  rw [← nsmul_add,sub_add_cancel]

theorem kernel_regular [Infinite G] :
    ∃ H : AddSubgroup G, Infinite H ∧ Regular H := by
  classical
  have chooseE : ∃ e, (multiples G e).Finite ∧
      ∀ n, 0 < n → (multiples G n).Finite → e ≠ 0 ∧ e ≤ n := by
    by_cases p : ∃ e, 0 < e ∧ (multiples G e).Finite
    · refine ⟨Nat.find p,(Nat.find_spec p).2,?_⟩
      intro n b f
      exact ⟨Nat.ne_of_gt (Nat.find_spec p).1,
        Nat.le_of_not_lt fun h => Nat.find_min p h ⟨b,f⟩⟩
    · refine ⟨0,(Set.finite_singleton 0).subset ?_,?_⟩
      · rintro _ ⟨x,rfl⟩
        exact zero_nsmul x
      · exact fun n b f => False.elim (p ⟨n,b,f⟩)
  obtain ⟨e,ef,minimal⟩ := chooseE
  let H := Kernel G e
  have kill : ∀ a : H, e • a = 0 := by
    intro a
    apply Subtype.ext
    exact (a.property : e • (a:G) = 0)
  refine ⟨H,?_,?_⟩
  · apply Classical.byContradiction
    intro h
    have : Finite H := not_infinite_iff_finite.mp h
    have t : (multiples H 1).Finite := Set.finite_range _
    have g : (multiples G 1).Finite := range_transfer ef t
    apply Set.infinite_univ (α:=G)
    exact g.subset fun x _ => ⟨x,one_nsmul x⟩
  · intro n f a
    by_cases nz : n=0
    · rw [nz,zero_nsmul]
    have ne := (minimal n (by omega) (range_transfer ef f)).1
    have red : ∀ x : H, n • x = (n%e) • x := by
      intro x
      have s := congrArg (fun k : Nat => k • x) (Nat.mod_add_div n e)
      change (n%e + e*(n/e)) • x = n • x at s
      rw [add_nsmul,mul_nsmul,kill,nsmul_zero,add_zero] at s
      exact s.symm
    have r : (multiples H (n%e)).Finite := by
      apply f.subset
      rintro _ ⟨x,rfl⟩
      exact ⟨x,red x⟩
    have t : n%e = 0 := by
      by_cases b : 0 < n%e
      · have := (minimal _ b (range_transfer ef r)).2
        have := Nat.mod_lt n (show 0 < e by omega)
        omega
      · omega
    rw [red,t,zero_nsmul]

end

section
variable {G : Type u} [AddCommGroup G] {F : Set G}

def upto (n : Nat) : Set Nat := {k | k ≤ n}

theorem upto_fin (n : Nat) : (upto n).Finite :=
  (Set.finite_lt_nat (n+1)).subset (fun _ h => Nat.lt_succ_of_le h)

/-- If n·G is infinite, a finite menu of shifts suffices to move any x
away from a prescribed finite set by adding n·y. -/
theorem shifts (f : F.Finite) {n : Nat} (inf : (multiples G n).Infinite) :
    ∃ Y : Set G, Y.Finite ∧ ∀ x : G, ∃ y ∈ Y, x+n • y ∉ F := by
  have pick : ∀ x, ∃ y : G, x+n • y ∉ F := by
    intro x
    obtain ⟨_,⟨y,rfl⟩,u⟩ := inf.exists_notMem_finite (f.image (fun t => t-x))
    exact ⟨y,fun a => u ⟨_,a,add_sub_cancel_left _ _⟩⟩
  let g := fun x => (pick x).choose
  refine ⟨insert 0 (g '' F), (f.image g).insert _,?_⟩
  intro x
  by_cases e : x ∈ F
  · exact ⟨g x,.inr ⟨x,e,rfl⟩,(pick x).choose_spec⟩
  · exact ⟨0,.inl rfl,by simp [e]⟩

theorem dodge (r : Regular G) (f : F.Finite) (N : Nat) :
    ∃ a : G, ∀ n : Nat, n ≤ N → n • a ∈ F → ∀ x : G, n • x = 0 := by
  induction N generalizing F with
  | zero =>
    refine ⟨0,?_⟩
    intro n h _ x
    rw [show n=0 by omega,zero_nsmul]
  | succ N ih =>
    by_cases b : (multiples G (N+1)).Finite
    · obtain ⟨a,p⟩ := ih f
      refine ⟨a,?_⟩
      intro n h t
      by_cases e : n=N+1
      · subst n
        exact r _ b
      · exact p n (by omega) t
    · obtain ⟨Y,yfin,t⟩ := shifts f b
      have u := finite_mix (fun (i : Nat) (y : G) => i • y) (upto_fin N) yfin
      have v := finite_mix (fun (x y : G) => x-y) f u
      obtain ⟨a,p⟩ := ih v
      obtain ⟨y,hy,g⟩ := t ((N+1) • a)
      refine ⟨a+y,?_⟩
      intro n h z
      rw [nsmul_add] at z
      by_cases e : n=N+1
      · subst n
        exact False.elim (g z)
      · have le : n ≤ N := by omega
        exact p n le ⟨_,z,n • y,⟨n,le,y,hy,rfl⟩,add_sub_cancel_right _ _⟩

/-- In the indicated finite window, any collision of two coefficients on
the freshly chosen letter must be a universal identity of G. -/
theorem avoid [Infinite G] (r : Regular G) (f : F.Finite) (N : Nat) :
    ∃ a : G, a ∉ F ∧ ∀ i j : Nat, i ≤ N → j ≤ N →
      i • a - j • a ∈ F → ∀ x : G, i • x = j • x := by
  have b := f.union (f.image (fun z => -z))
  obtain ⟨a,p⟩ := dodge r b (N+1)
  refine ⟨a,?_,?_⟩
  · intro aF
    have all : ∀ x : G, 1 • x = 0 := p 1 (by omega) (.inl (by simpa only [one_nsmul] using aF))
    obtain ⟨x,_,g⟩ := Set.infinite_univ.exists_notMem_finite (Set.finite_singleton (0:G))
    exact g (by simpa [one_nsmul] using all x)
  · intro i j hi hj d x
    have eq : ∀ (k l : Nat), k ≤ N → l ≤ k → k • a - l • a ∈ F ∪ ((fun z => -z) '' F) →
        k • x = l • x := by
      intro k l cap le t
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
      rw [add_nsmul,add_sub_cancel_left] at t
      rw [add_nsmul,p s (by omega) t x,add_zero]
    rcases Nat.le_total j i with ji | ij
    · exact eq i j hi ji (.inl d)
    · exact (eq j i hj ij (.inr ⟨_,d,neg_sub _ _⟩)).symm

end

section
variable {G : Type u} [AddCommGroup G]

/-- Auxiliary order zero has sum 0. -/
def Sums (C : Set G) (h : Nat) : Set G :=
  {x | ∃ L : List G, L.length = h ∧ (∀ z ∈ L, z ∈ C) ∧ L.sum = x}

def Plus (A B : Set G) : Set G := Mix (· + ·) A B

variable {C D : Set G} {h k : Nat} {x y : G}

theorem sums_zero (C : Set G) : 0 ∈ Sums C 0 := ⟨[],rfl,by simp,rfl⟩

theorem sum_zero : x ∈ Sums C 0 ↔ x = 0 := by
  constructor
  · rintro ⟨L,l,_,rfl⟩
    rw [List.eq_nil_of_length_eq_zero l,List.sum_nil]
  · rintro rfl
    exact sums_zero C

theorem sum_mono (w : x ∈ Sums C h) (s : C ⊆ D) : x ∈ Sums D h := by
  obtain ⟨L,l,m,e⟩ := w
  exact ⟨L,l,fun z p => s (m z p),e⟩

theorem sum_add (a : x ∈ Sums C h) (b : y ∈ Sums C k) : x+y ∈ Sums C (h+k) := by
  obtain ⟨L,rfl,m,rfl⟩ := a
  obtain ⟨R,rfl,n,rfl⟩ := b
  exact ⟨L++R,List.length_append,fun z p =>
    (List.mem_append.mp p).elim (m z) (n z),List.sum_append⟩

theorem sum_one : x ∈ Sums C 1 ↔ x ∈ C := by
  constructor
  · rintro ⟨L,l,m,rfl⟩
    cases L with
    | nil => simp at l
    | cons a L =>
      have q : L=[] := by simpa using l
      subst L
      simpa using m a (by simp)
  · intro e
    exact ⟨[x],rfl,by simpa,by simp⟩

theorem sum_succ : x ∈ Sums C (h+1) ↔ ∃ a ∈ C, ∃ b ∈ Sums C h, a+b=x := by
  constructor
  · rintro ⟨L,l,p,rfl⟩
    cases L with
    | nil => simp at l
    | cons a L =>
      obtain ⟨b,c⟩ := List.forall_mem_cons.mp p
      exact ⟨a,b,_,⟨L,by simpa using l,c,rfl⟩,List.sum_cons.symm⟩
  · rintro ⟨a,p,b,s,rfl⟩
    rw [Nat.add_comm]
    exact sum_add (sum_one.mpr p) s

theorem sum_repeat (n : Nat) (a : x ∈ C) : n • x ∈ Sums C n :=
  ⟨List.replicate n x,List.length_replicate,fun _ t =>
    (List.mem_replicate.mp t).2.symm ▸ a,List.sum_replicate _ _⟩

theorem pad_zero (c : 0 ∈ C) (s : x ∈ Sums C h) (le : h ≤ k) : x ∈ Sums C k := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le le
  simpa only [nsmul_zero,add_zero] using sum_add s (sum_repeat b c)

theorem sums_finite (c : C.Finite) (h : Nat) : (Sums C h).Finite := by
  induction h with
  | zero => exact (Set.finite_singleton 0).subset fun _ w => sum_zero.mp w
  | succ h ih =>
    exact (finite_mix (· + ·) c ih).subset fun _ w => sum_succ.mp w

theorem sum_singleton (s : x ∈ Sums {y} h) : x = h • y := by
  induction h generalizing x with
  | zero => rw [sum_zero.mp s,zero_nsmul]
  | succ h ih =>
    obtain ⟨a,p,b,r,rfl⟩ := sum_succ.mp s
    change a = y at p
    rw [p,ih r,succ_nsmul,add_comm]

theorem sum_split (w : x ∈ Sums (C ∪ D) h) :
    ∃ i j a b, i+j=h ∧ a+b=x ∧ a ∈ Sums C i ∧ b ∈ Sums D j := by
  induction h generalizing x with
  | zero =>
    rw [sum_zero.mp w]
    exact ⟨0,0,0,0,rfl,add_zero _,sums_zero _,sums_zero _⟩
  | succ h ih =>
    obtain ⟨z,p,t,r,rfl⟩ := sum_succ.mp w
    obtain ⟨i,j,a,b,l,rfl,u,v⟩ := ih r
    rcases p with p | p
    · exact ⟨i+1,j,z+a,b,by omega,add_assoc _ _ _,sum_succ.mpr ⟨z,p,a,u,rfl⟩,v⟩
    · exact ⟨i,j+1,a,z+b,by omega,add_left_comm _ _ _,u,sum_succ.mpr ⟨z,p,b,v,rfl⟩⟩

theorem sum_mix : x ∈ Sums (Plus C D) h ↔ ∃ a ∈ Sums C h, ∃ b ∈ Sums D h, a+b=x := by
  induction h generalizing x with
  | zero =>
    constructor
    · intro w
      exact ⟨0,sums_zero _,0,sums_zero _,(add_zero _).trans (sum_zero.mp w).symm⟩
    · rintro ⟨a,u,b,v,rfl⟩
      rw [sum_zero.mp u,sum_zero.mp v,add_zero]
      exact sums_zero _
  | succ h ih =>
    constructor
    · intro w
      obtain ⟨_,⟨a,u,b,v,rfl⟩,z,p,rfl⟩ := sum_succ.mp w
      obtain ⟨c,r,d,s,rfl⟩ := ih.mp p
      exact ⟨a+c,sum_succ.mpr ⟨a,u,c,r,rfl⟩,b+d,sum_succ.mpr ⟨b,v,d,s,rfl⟩,by ac_rfl⟩
    · rintro ⟨a,u,b,v,rfl⟩
      obtain ⟨a',p,c,r,rfl⟩ := sum_succ.mp u
      obtain ⟨b',q,d,s,rfl⟩ := sum_succ.mp v
      exact sum_succ.mpr ⟨a'+b',⟨a',p,b',q,rfl⟩,
        c+d,ih.mpr ⟨c,r,d,s,rfl⟩,by ac_rfl⟩

theorem foldl_eq_add (a : G) (L : List G) : L.foldl (· + ·) a = a + L.sum := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => rw [List.foldl_cons,ih,List.sum_cons,add_assoc]

theorem word_iff (p : 0 < h) :
    ProductIntersections.Word (· + ·) (fun z => z ∈ C) h x ↔ x ∈ Sums C h := by
  constructor
  · rintro ⟨_,l,⟨a,L,rfl,rfl⟩,u⟩
    exact ⟨_,l,u,(List.sum_cons.trans (foldl_eq_add a L).symm)⟩
  · rintro ⟨L,l,u,rfl⟩
    cases L with
    | nil => simp at l; omega
    | cons a L =>
      exact ⟨_,l,⟨a,L,rfl,(foldl_eq_add a L).trans List.sum_cons.symm⟩,u⟩

end

section
variable {G : Type u} [AddCommGroup G] [Infinite G] {F : Set G} {h : Nat}

/-- Split a requested value into h letters. Inside the finite window,
any short sum of the new letters must be a whole number of copies of the
request, using at least h letters per copy. This handles torsion too. -/
theorem fresh_packet (r : Regular G) (f : F.Finite) (N : Nat) (hp : 0 < h) (x : G) :
    ∃ P : Set G, P.Finite ∧ x ∈ Sums P h ∧
      (2 ≤ h → ∃ a ∈ P, a ∉ F) ∧
      ∀ k ≤ N, ∀ y ∈ F, y ∈ Sums P k → ∃ m : Nat, y = m • x ∧ h*m ≤ k := by
  induction h generalizing F x with
  | zero => omega
  | succ h ih =>
    by_cases zh : h = 0
    · subst h
      refine ⟨{x},Set.finite_singleton _,sum_one.mpr rfl,fun le => by omega,?_⟩
      intro k _ y _ p
      exact ⟨k,sum_singleton p,by omega⟩
    have h0 : 0 < h := by omega
    let scal := fun (x : G) (i : Nat) => i • x
    have diff := finite_mix (fun (u v : G) => u-v) f ((upto_fin N).image (scal x))
    obtain ⟨a,g,d⟩ := avoid r (f.union diff) N
    have diff' := finite_mix (fun (u v : G) => u-v) f ((upto_fin N).image (scal a))
    obtain ⟨Q,q,w,_,t⟩ := ih diff' h0 (x-a)
    let P := {a} ∪ Q
    have inc : Q ⊆ P := fun _ b => .inr b
    have ap : a ∈ P := .inl rfl
    refine ⟨P,(Set.finite_singleton _).union q,
      sum_succ.mpr ⟨a,ap,x-a,sum_mono w inc,add_sub_cancel _ _⟩,
      fun _ => ⟨a,ap,fun e => g (.inl e)⟩,?_⟩
    intro k bound y yf p
    obtain ⟨u,v,b,c,l,s,bp,cp⟩ := sum_split p
    rw [sum_singleton bp] at s
    have uN : u ≤ N := by omega
    have cf : c ∈ Mix (fun (s t : G) => s-t) F (scal a '' upto N) :=
      ⟨y,yf,u • a,⟨u,uN,rfl⟩,by rw [← s]; exact add_sub_cancel_left _ _⟩
    obtain ⟨m,mx,mh⟩ := t v (by omega) c cf cp
    rw [mx,nsmul_sub] at s
    have mN : m ≤ N := by
      have := Nat.le_mul_of_pos_left m h0
      omega
    have eq : u • a - m • a = y - m • x := by
      rw [← s]
      abel
    have co := d u m uN mN (.inr ⟨y,yf,m • x,⟨m,mN,rfl⟩,eq.symm⟩)
    have yx : y = m • x := by
      rw [← sub_eq_zero,← eq,co a,sub_self]
    rcases Nat.le_total m u with mu | um
    · exact ⟨m,yx,by rw [Nat.succ_mul]; omega⟩
    · have := Nat.mul_le_mul_left h um
      exact ⟨u,yx.trans (co x).symm,by rw [Nat.succ_mul]; omega⟩

end

section
variable {G : Type u} [AddCommGroup G]

structure Table (T : Nat → Set G) : Prop where
  finite : ∀ h, (T h).Finite
  base : ∀ x, x ∈ T 0 ↔ x = 0
  zero : 0 ∈ T 1
  plus : ∀ i j x y, x ∈ T i → y ∈ T j → x+y ∈ T (i+j)

def Clean (T : Nat → Set G) (h : Nat) : Prop :=
  ∀ z ∈ T h, z ∈ Sums (T 1) h

def Displays (T : Nat → Set G) (X : Nat → Prop) : Prop :=
  ∀ h, 0 < h → (X h ↔ Clean T h)

variable {T : Nat → Set G} {h k : Nat} {x : G} {F : Set G}

theorem Table.sums (t : Table T) (w : x ∈ Sums (T 1) h) : x ∈ T h := by
  induction h generalizing x with
  | zero => exact (t.base x).mpr (sum_zero.mp w)
  | succ h ih =>
    obtain ⟨a,p,b,d,rfl⟩ := sum_succ.mp w
    rw [Nat.add_comm]
    exact t.plus _ _ _ _ p (ih d)

theorem Table.neutral (t : Table T) (h : Nat) : 0 ∈ T h :=
  t.sums (pad_zero t.zero (sums_zero _) (by omega))

theorem Table.raise (t : Table T) (p : x ∈ T h) (le : h ≤ k) : x ∈ T k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le le
  simpa only [add_zero] using t.plus h s x _ p (t.neutral s)

theorem Table.multiple (t : Table T) (p : x ∈ T h) (i : Nat) : i • x ∈ T (h*i) := by
  induction i with
  | zero => rw [Nat.mul_zero,zero_nsmul]; exact t.neutral _
  | succ i ih =>
    rw [Nat.mul_succ,succ_nsmul]
    exact t.plus _ _ _ _ ih p

def Window (T : Nat → Set G) (F : Set G) (n : Nat) : Set G :=
  Mix (fun a b => a-b) (Sums F n) (Plus (Sums F n) (T n))

theorem Table.small_window (t : Table T) (f : F.Finite) (n : Nat) :
    (Window T F n).Finite :=
  finite_mix _ (sums_finite f n) (finite_mix _ (sums_finite f n) (t.finite n))

theorem window_incl (t : Table T) (o : 0 ∈ F) {n i j : Nat} {y a b : G}
    (hi : h ≤ n) (ii : i ≤ n) (ji : j ≤ n) (u : a ∈ Sums F h)
    (d : b ∈ Sums F i) (p : y ∈ T j) :
    a - (b + y) ∈ Window T F n :=
  ⟨a,pad_zero o u hi,b+y,⟨b,pad_zero o d ii,y,t.raise p ji,rfl⟩,rfl⟩

theorem letter_in_window (t : Table T) (o : 0 ∈ F) {n : Nat} (hn : 1 ≤ n) (p : x ∈ F) :
    x ∈ Window T F n := by
  simpa only [add_zero,sub_zero] using window_incl t o hn (Nat.zero_le _) (Nat.zero_le _)
    (sum_one.mpr p) (sums_zero F) (t.neutral 0)

noncomputable def order (n : Nat) := ProductIntersections.task n + 2

structure Packet (T : Nat → Set G) (w : Nat → G) (n : Nat) (F P : Set G) : Prop where
  finite : P.Finite
  new : ∃ a ∈ P, a ∉ F
  target : w (order n) ∈ Sums P (order n)
  safe : ∀ k ≤ n, ∀ y ∈ Window T F n, y ∈ Sums P k → y ∈ T k

variable {w : Nat → G}

theorem packet_exists [Infinite G] (r : Regular G) (t : Table T) (s : ∀ h, w h ∈ T h)
    (n : Nat) (f : F.Finite) : ∃ P, Packet T w n F P := by
  have h2 : 2 ≤ order n := by unfold order; omega
  obtain ⟨P,p,d,g,e⟩ := fresh_packet (h:=order n) r (f.union (t.small_window f n))
    n (by omega) (w (order n))
  obtain ⟨a,b,c⟩ := g h2
  refine ⟨P,p,⟨a,b,fun u => c (.inl u)⟩,d,?_⟩
  intro k kn y u v
  obtain ⟨i,m,h⟩ := e k kn y (.inr u) v
  rw [m]
  exact t.raise (t.multiple (s _) i) h

structure Construction (T : Nat → Set G) (w : Nat → G)
    (F P : Nat → Set G) : Prop where
  start : F 0 = T 1
  step : ∀ n, F (n+1) = F n ∪ P n
  sample : ∀ n, Packet T w n (F n) (P n)

def accumulate (C : Set G) (new : Nat → Set G → Set G) : Nat → Set G
  | 0 => C
  | n+1 => accumulate C new n ∪ new n (accumulate C new n)

theorem choose_packets [Infinite G] (r : Regular G) (t : Table T) (s : ∀ h, w h ∈ T h) :
    ∃ F P, Construction T w F P := by
  classical
  let new := fun (n : Nat) (U : Set G) =>
    if f : U.Finite then (packet_exists r t s n f).choose else ∅
  have g : ∀ n U, U.Finite → Packet T w n U (new n U) := by
    intro n U f
    unfold new
    rw [dite_eq_left f]
    exact (packet_exists r t s n f).choose_spec
  let F := accumulate (T 1) new
  have fin : ∀ n, (F n).Finite := by
    intro n
    induction n with
    | zero => exact t.finite 1
    | succ n ih => exact ih.union (g n _ ih).finite
  exact ⟨F,fun n => new n (F n),rfl,fun _ => rfl,fun n => g n _ (fin n)⟩

end

section
variable {G : Type u} [AddCommGroup G]
  {T F P : Nat → Set G} {w : Nat → G} {x : G} {h n q k : Nat}

def Cut (C : Set G) (P : Nat → Set G) (q n : Nat) : Set G :=
  {x | x ∈ C ∨ ∃ k, q ≤ k ∧ k < n ∧ x ∈ P k}

def Tail (C : Set G) (P : Nat → Set G) (q : Nat) : Set G :=
  {x | x ∈ C ∨ ∃ k, q ≤ k ∧ x ∈ P k}

theorem eventually_sum {A : Set G} {B : Nat → Set G}
    (e : ∀ z ∈ A, ∃ k, ∀ n, k ≤ n → z ∈ B n) (s : x ∈ Sums A h) :
    ∃ k, ∀ n, k ≤ n → x ∈ Sums (B n) h := by
  induction h generalizing x with
  | zero => exact ⟨0,fun _ _ => sum_zero.mpr (sum_zero.mp s)⟩
  | succ h ih =>
    obtain ⟨a,p,b,d,rfl⟩ := sum_succ.mp s
    obtain ⟨i,y⟩ := e a p
    obtain ⟨j,z⟩ := ih d
    exact ⟨i+j,fun n g => sum_succ.mpr ⟨a,y _ (by omega),b,z _ (by omega),rfl⟩⟩

theorem Construction.rise (c : Construction T w F P) (e : q ≤ n) : F q ⊆ F n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le e
  induction j with
  | zero => exact fun _ p => p
  | succ j ih =>
    rw [Nat.add_succ,c.step]
    exact fun _ p => .inl (ih (by omega) p)

theorem Construction.core (c : Construction T w F P) (n : Nat) : T 1 ⊆ F n := by
  rw [← c.start]
  exact c.rise (by omega)

theorem Construction.old (c : Construction T w F P) (e : k < n) : P k ⊆ F n := by
  intro z p
  apply c.rise (show k+1 ≤ n by omega)
  rw [c.step]
  exact .inr p

theorem Construction.contains (c : Construction T w F P) (q n : Nat) :
    Cut (T 1) P q n ⊆ F n := by
  rintro z (p | ⟨k,_,u,v⟩)
  · exact c.core n p
  · exact c.old u v

/-- Remove the latest group of summands. Any residual still needed by the
earlier groups is protected by that step's finite window. -/
theorem Construction.cut (c : Construction T w F P) (t : Table T) (hq : h ≤ q)
    (old : x ∈ Sums (F q) h) (n : Nat) :
    ∀ i j y z, i+j=h → y+z=x → y ∈ Sums (Cut (T 1) P q n) i → z ∈ T j → x ∈ T h := by
  have small : ∀ m, m ≤ q → Cut (T 1) P q m ⊆ T 1 := by
    rintro m mq a (d | ⟨k,qk,km,_⟩)
    · exact d
    · omega
  have base : ∀ m, m ≤ q → ∀ i j y z, i+j=h → y+z=x →
      y ∈ Sums (Cut (T 1) P q m) i → z ∈ T j → x ∈ T h := by
    intro m mq i j y z l s u v
    rw [← l,← s]
    exact t.plus _ _ _ _ (t.sums (sum_mono u (small m mq))) v
  induction n with
  | zero => exact base 0 (by omega)
  | succ n ih =>
    by_cases e : n+1 ≤ q
    · exact base _ e
    have qn : q ≤ n := by omega
    have inc : Cut (T 1) P q (n+1) ⊆ Cut (T 1) P q n ∪ P n := by
      rintro a (d | ⟨k,qk,kn,u⟩)
      · exact .inl (.inl d)
      · by_cases y : k = n
        · subst k
          exact .inr u
        · exact .inl (.inr ⟨k,qk,by omega,u⟩)
    intro i j y z l s u v
    obtain ⟨a,b,f,g,d,rfl,r,k⟩ := sum_split (sum_mono u inc)
    have xF := sum_mono old (c.rise qn)
    have rF := sum_mono r (c.contains q n)
    have win := window_incl t (c.core n t.zero) (Nat.le_trans hq qn) (by omega) (by omega)
      xF rF v
    have e : x - (f+z) = g := by rw [← s]; abel
    rw [e] at win
    have gT := (c.sample n).safe b (by omega) g win k
    exact ih a (b+j) f (g+z) (by omega) ((add_assoc _ _ _).symm.trans s)
      r (t.plus _ _ _ _ gT v)

/-- The persistent sums are contained in the prescribed table. -/
theorem Construction.upper (c : Construction T w F P) (t : Table T)
    (p : ∀ q, x ∈ Sums (Tail (T 1) P q) h) : x ∈ T h := by
  have cap : ∀ z ∈ Tail (T 1) P 0, ∃ k, ∀ n, k ≤ n → z ∈ F n := by
    rintro z (e | ⟨i,_,e⟩)
    · exact ⟨0,fun n _ => c.core n e⟩
    · exact ⟨i+1,fun n r => c.old r e⟩
  obtain ⟨i,a⟩ := eventually_sum cap (p 0)
  let q := i+h
  have cap' : ∀ z ∈ Tail (T 1) P q, ∃ k, ∀ n, k ≤ n → z ∈ Cut (T 1) P q n := by
    rintro z (e | ⟨j,b,e⟩)
    · exact ⟨0,fun _ _ => .inl e⟩
    · exact ⟨j+1,fun _ r => .inr ⟨j,b,r,e⟩⟩
  obtain ⟨n,u⟩ := eventually_sum cap' (p q)
  exact c.cut t (show h ≤ q by unfold q; omega) (a q (by unfold q; omega)) n
    h 0 x 0 rfl (add_zero _) (u n (Nat.le_refl _)) (t.neutral _)

def Strict (A : Nat → Set G) : Prop :=
  ∀ q, A (q+1) ⊆ A q ∧ ∃ z ∈ A q, z ∉ A (q+1)

theorem Construction.strict (c : Construction T w F P) (t : Table T) :
    Strict (Tail (T 1) P) := by
  intro q
  obtain ⟨a,p,r⟩ := (c.sample q).new
  refine ⟨?_,a,.inr ⟨q,Nat.le_refl _,p⟩,?_⟩
  · rintro z (e | ⟨j,hj,u⟩)
    · exact .inl e
    · exact .inr ⟨j,by omega,u⟩
  · rintro (e | ⟨j,hj,u⟩)
    · exact r (c.core q e)
    · have aF := c.old hj p
      have win := letter_in_window (n:=j) t (c.core j t.zero) (by omega) aF
      have aT := (c.sample j).safe 1 (by omega) a win (sum_one.mpr u)
      exact r (c.core q aT)

theorem Construction.lower (c : Construction T w F P) (h2 : 2 ≤ h) (q : Nat) :
    w h ∈ Sums (Tail (T 1) P q) h := by
  obtain ⟨n,qn,s⟩ := ProductIntersections.scheduled (h-2) q
  have e : order n = h := by unfold order; omega
  have p := (c.sample n).target
  rw [e] at p
  exact sum_mono p (fun _ r => .inr ⟨n,qn,r⟩)

end

section
variable {G : Type u} [AddCommGroup G] {H : Type v} [AddCommGroup H]
  {T : Nat → Set G} {C : Set G} {A : Nat → Set G} {X : Nat → Prop}

structure Chain (C : Set G) (X : Nat → Prop) (A : Nat → Set G) : Prop where
  strict : Strict A
  core : ∀ z, z ∈ C ↔ ∀ n, z ∈ A n
  orders : ∀ h, 0 < h → (X h ↔ ∀ z, (∀ n, z ∈ Sums (A n) h) ↔ z ∈ Sums C h)

/-- Realize the table's spectrum, sampling only one witness per missing order. -/
theorem Table.realize [Infinite G] (r : Regular G) (t : Table T) (d : Displays T X) :
    ∃ A, Chain (T 1) X A := by
  have labels : ∀ h, ∃ z ∈ T h, ¬ X h → 0 < h → z ∉ Sums (T 1) h := by
    intro h
    by_cases a : ¬ X h ∧ 0 < h
    · apply Classical.byContradiction
      intro no
      apply a.1
      apply (d h a.2).mpr
      intro z f
      exact Classical.byContradiction fun e => no ⟨z,f,fun _ _ => e⟩
    · exact ⟨0,t.neutral _,fun e p => False.elim (a ⟨e,p⟩)⟩
  let w := fun h => (labels h).choose
  have s : ∀ h, w h ∈ T h := fun h => (labels h).choose_spec.1
  obtain ⟨F,P,c⟩ := choose_packets r t s
  let A := Tail (T 1) P
  refine ⟨A,c.strict t,?_,?_⟩
  · intro z
    exact ⟨fun p _ => .inl p,fun u => c.upper t (fun q => sum_one.mpr (u q))⟩
  · intro h pos
    constructor
    · intro good z
      exact ⟨fun u => (d h pos).mp good z (c.upper t u),
        fun u _ => sum_mono u (fun _ p => .inl p)⟩
    · intro e
      apply Classical.byContradiction
      intro bad
      have h2 : 2 ≤ h := by
        by_cases h1 : h = 1
        · subst h
          exact False.elim (bad ((d 1 pos).mpr (fun _ p => sum_one.mpr p)))
        · omega
      exact (labels h).choose_spec.2 bad pos ((e (w h)).mp (c.lower h2))

theorem sums_map (f : G →+ H) (C : Set G) (h : Nat) :
    Sums (f '' C) h = f '' Sums C h := by
  induction h with
  | zero =>
    apply Set.ext
    intro y
    constructor
    · intro b
      exact ⟨0,sums_zero _,f.map_zero.trans (sum_zero.mp b).symm⟩
    · rintro ⟨z,t,rfl⟩
      rw [sum_zero.mp t,f.map_zero]
      exact sums_zero _
  | succ h ih =>
    apply Set.ext
    intro y
    constructor
    · intro b
      obtain ⟨_,⟨x,a,rfl⟩,w,p,rfl⟩ := sum_succ.mp b
      rw [ih] at p
      obtain ⟨z,t,rfl⟩ := p
      exact ⟨x+z,sum_succ.mpr ⟨x,a,z,t,rfl⟩,f.map_add _ _⟩
    · rintro ⟨z,t,rfl⟩
      obtain ⟨x,a,w,p,rfl⟩ := sum_succ.mp t
      apply sum_succ.mpr
      rw [ih]
      exact ⟨_,⟨x,a,rfl⟩,_,⟨w,p,rfl⟩,(f.map_add _ _).symm⟩

theorem all_image {f : G →+ H} (inj : Function.Injective f) (P : Nat → Set G)
    (y : H) :
    (∀ n, y ∈ f '' P n) ↔ ∃ z, (∀ n, z ∈ P n) ∧ f z = y := by
  constructor
  · intro s
    obtain ⟨z,_,rfl⟩ := s 0
    refine ⟨z,?_,rfl⟩
    intro n
    obtain ⟨b,p,e⟩ := s n
    rw [← inj e]
    exact p
  · rintro ⟨z,u,rfl⟩ n
    exact ⟨z,u n,rfl⟩

theorem Chain.map {f : G →+ H} (a : Chain C X A) (inj : Function.Injective f) :
    Chain (f '' C) X (fun n => f '' A n) := by
  refine ⟨?_,?_,?_⟩
  · intro q
    obtain ⟨t,z,p,u⟩ := a.strict q
    refine ⟨Set.image_mono t,f z,⟨z,p,rfl⟩,?_⟩
    rintro ⟨b,r,e⟩
    exact u (inj e ▸ r)
  · intro y
    rw [all_image inj A y]
    exact ⟨fun ⟨z,p,t⟩ => ⟨z,(a.core z).mp p,t⟩,
      fun ⟨z,p,t⟩ => ⟨z,(a.core z).mpr p,t⟩⟩
  · intro h pos
    rw [a.orders h pos]
    have tr : ∀ y, (∀ n, y ∈ Sums (f '' A n) h) ↔
        ∃ z, (∀ n, z ∈ Sums (A n) h) ∧ f z = y := by
      intro y
      simp only [sums_map]
      exact all_image inj (fun n => Sums (A n) h) y
    rw [sums_map]
    constructor
    · intro g y
      rw [tr y]
      exact ⟨fun ⟨z,p,e⟩ => ⟨z,(g z).mp p,e⟩,fun ⟨z,p,e⟩ => ⟨z,(g z).mpr p,e⟩⟩
    · intro g x
      have e := g (f x)
      rw [tr] at e
      constructor
      · intro u
        obtain ⟨z,p,y⟩ := e.mp ⟨x,u,rfl⟩
        exact inj y ▸ p
      · intro u
        obtain ⟨z,p,y⟩ := e.mpr ⟨x,u,rfl⟩
        exact inj y ▸ p

end

section
variable {G : Type u} [AddCommGroup G] {F D : Set G} {N d h : Nat} {x y a : G}

/-! ## One omitted order, with finite avoidance

The four-point shape used in the unbounded exponent case is adapted from
E. Badalov, Sumset intersection spectra with a common core in every
infinite abelian group, DOI 10.6084/m9.figshare.35188537, Section 3.
The isolation conditions here allow finite cores to be combined. -/

structure Isolated (F : Set G) (N d : Nat) (D : Set G) (y : G) : Prop where
  finite : D.Finite
  zero : 0 ∈ D
  separate : ∀ n ≤ N, ∀ z ∈ F, z ∈ Sums D n → z = 0
  gap : ∀ z ∈ F, y-z ∉ Sums D d
  absorb : ∀ a ∈ D, y+a ∈ Sums D (d+1)
  pair : y+y ∈ Sums D (d+d)

def Digit (a : G) (d : Nat) : Set G := {0,a,(d+2) • a,(d+3) • a}

theorem digit_sum (w : x ∈ Sums (Digit a d) h) :
    ∃ k : Nat, x = k • a ∧ k ≤ h*(d+3) ∧ (k ≤ h ∨ d+2 ≤ k) := by
  induction h generalizing x with
  | zero => exact ⟨0,(sum_zero.mp w).trans (zero_nsmul _).symm,by omega,by omega⟩
  | succ h ih =>
    obtain ⟨b,p,z,t,rfl⟩ := sum_succ.mp w
    obtain ⟨k,rfl,cap,g⟩ := ih t
    rw [Nat.succ_mul]
    rcases p with rfl | rfl | rfl | p
    · exact ⟨k,zero_add _,by omega,by omega⟩
    · exact ⟨k+1,(add_comm _ _).trans (succ_nsmul _ _).symm,by omega,by omega⟩
    · exact ⟨d+2+k,(add_nsmul _ _ _).symm,by omega,by omega⟩
    · change b = (d+3) • a at p
      subst b
      exact ⟨d+3+k,(add_nsmul _ _ _).symm,by omega,by omega⟩

theorem digit_absorb (big : 2 ≤ d) (p : x ∈ Digit a d) :
    (d+1) • a + x ∈ Sums (Digit a d) (d+1) := by
  have z : 0 ∈ Digit a d := .inl rfl
  have small : a ∈ Digit a d := .inr (.inl rfl)
  have lo : (d+2) • a ∈ Digit a d := .inr (.inr (.inl rfl))
  have hi : (d+3) • a ∈ Digit a d := .inr (.inr (.inr rfl))
  rcases p with rfl | rfl | rfl | p
  · rw [add_zero]
    exact sum_repeat _ small
  · rw [← succ_nsmul]
    exact pad_zero z (sum_one.mpr lo) (by omega)
  · rw [← add_nsmul,show d+1+(d+2) = d+(d+3) by omega,add_nsmul]
    exact sum_add (sum_repeat _ small) (sum_one.mpr hi)
  · change x = (d+3) • a at p
    rw [p,← add_nsmul,show d+1+(d+3) = d+2+(d+2) by omega,add_nsmul]
    exact pad_zero z (sum_add (sum_one.mpr lo) (sum_one.mpr lo)) (by omega)

theorem digit_pair (a : G) (big : 2 ≤ d) :
    (d+1) • a + (d+1) • a ∈ Sums (Digit a d) (d+d) := by
  have small : a ∈ Digit a d := .inr (.inl rfl)
  have lo : (d+2) • a ∈ Digit a d := .inr (.inr (.inl rfl))
  rw [← add_nsmul,show d+1+(d+1) = d+(d+2) by omega,add_nsmul]
  exact pad_zero (.inl rfl) (sum_add (sum_repeat d small) (sum_one.mpr lo)) (by omega)

def FiniteExponent (G : Type u) [AddCommGroup G] : Prop :=
  ∃ e : Nat, 0 < e ∧ ∀ a : G, e • a = 0

theorem indices_equal (u : ¬ FiniteExponent G) {i j : Nat}
    (p : ∀ a : G, i • a = j • a) : i = j := by
  have le : ∀ m n : Nat, (∀ a : G, m • a = n • a) → m ≤ n := by
    intro m n g
    by_cases r : m ≤ n
    · exact r
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ m by omega)
    apply False.elim
    apply u
    refine ⟨k,by omega,?_⟩
    intro a
    have h := g a
    rw [add_nsmul] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  exact Nat.le_antisymm (le _ _ p) (le _ _ (fun a => (p a).symm))

theorem isolated_large [Infinite G] (r : Regular G) (u : ¬ FiniteExponent G)
    (f : F.Finite) (big : 2 ≤ d) (cap : d ≤ N) : ∃ D y, Isolated F N d D y := by
  let M := N*(d+3)+d+1
  obtain ⟨a,_,g⟩ := avoid r f M
  have eq : ∀ i j : Nat, i ≤ M → j ≤ M → i • a - j • a ∈ F → i = j :=
    fun i j p q t => indices_equal u (g i j p q t)
  refine ⟨Digit a d,(d+1) • a,?_,.inl rfl,?_,?_,fun _ p => digit_absorb big p,digit_pair a big⟩
  · unfold Digit
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  · intro n hn z fz s
    obtain ⟨k,rfl,b,_⟩ := digit_sum s
    have := Nat.mul_le_mul_right (d+3) hn
    have e := eq k 0 (by unfold M; omega) (by omega) (by rw [zero_nsmul,sub_zero]; exact fz)
    rw [e,zero_nsmul]
  · intro z fz s
    obtain ⟨k,l,b,t⟩ := digit_sum s
    have := Nat.mul_le_mul_right (d+3) cap
    have e := eq (d+1) k (by unfold M; omega) (by unfold M; omega)
      (by rw [← l,sub_sub_cancel]; exact fz)
    omega

end

section
variable {G : Type u} [AddCommGroup G] {F L : Set G} {N d h : Nat} {x a : G}

/-! ## Finite exponent: build an isolated family of cyclic directions -/

structure Line (F L : Set G) (a : G) : Prop where
  finite : L.Finite
  zero : 0 ∈ L
  member : a ∈ L
  nonzero : a ≠ 0
  plus : ∀ x ∈ L, ∀ y ∈ L, x+y ∈ L
  back : ∀ x ∈ L, x-a ∈ L
  apart : ∀ z ∈ L, z ∈ F → z = 0

theorem Line.sum (l : Line F L a) (p : x ∈ Sums L h) : x ∈ L := by
  induction h generalizing x with
  | zero => rw [sum_zero.mp p]; exact l.zero
  | succ h ih =>
    obtain ⟨b,r,c,s,rfl⟩ := sum_succ.mp p
    exact l.plus b r c (ih s)

theorem new_line [Infinite G] (r : Regular G) (b : FiniteExponent G)
    (f : F.Finite) : ∃ L a, Line F L a := by
  obtain ⟨e,ep,g⟩ := b
  obtain ⟨a,out,eq⟩ := avoid r (f.insert 0) e
  let L : Set G := Set.range (fun n : Nat => n • a)
  have red : ∀ n : Nat, (n%e) • a = n • a := by
    intro n
    have t := congrArg (fun k : Nat => k • a) (Nat.mod_add_div n e)
    change (n%e + e*(n/e)) • a = n • a at t
    rw [add_nsmul,mul_nsmul,g,nsmul_zero,add_zero] at t
    exact t
  refine ⟨L,a,?_,⟨0,zero_nsmul _⟩,⟨1,one_nsmul _⟩,fun p => out (.inl p),?_,?_,?_⟩
  · apply ((upto_fin e).image (fun k : Nat => k • a)).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨n%e,Nat.le_of_lt (Nat.mod_lt n ep),red n⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨i+j,add_nsmul _ _ _⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨i+e-1,?_⟩
    change (i+e-1) • a = i • a-a
    apply eq_sub_iff_add_eq.mpr
    rw [← succ_nsmul,show i+e-1+1=i+e by omega,add_nsmul,g,add_zero]
  · rintro _ ⟨n,rfl⟩ p
    have u : (n%e) • a - (0:Nat) • a ∈ insert (0:G) F := by
      rw [zero_nsmul,sub_zero,red]
      exact .inr p
    have t := eq (n%e) 0 (Nat.le_of_lt (Nat.mod_lt n ep)) (Nat.zero_le _) u a
    rw [zero_nsmul,red] at t
    exact t

/-- In k independent cyclic directions the sum y of the chosen generators
requires all k directions. Translating by a member of F must not shorten it. -/
structure Directions (F : Set G) (N k : Nat) (D : Set G) (y : G) : Prop where
  finite : D.Finite
  zero : 0 ∈ D
  separate : ∀ n ≤ N, ∀ z ∈ F, z ∈ Sums D n → z = 0
  distance : ∀ n < k, ∀ z ∈ F, y-z ∉ Sums D n
  absorb : ∀ a ∈ D, y+a ∈ Sums D k
  pair : y+y ∈ Sums D k

theorem directions [Infinite G] (r : Regular G) (b : FiniteExponent G)
    (f : F.Finite) {k : Nat} (cap : k ≤ N) : ∃ D y, Directions F N k D y := by
  induction k with
  | zero =>
    refine ⟨{0},0,Set.finite_singleton _,rfl,?_,?_,?_,?_⟩
    · intro n _ z _ u
      rw [sum_singleton u,nsmul_zero]
    · intro n h; omega
    · intro a m
      change a = 0 at m
      rw [m,add_zero]
      exact sums_zero _
    · rw [add_zero]; exact sums_zero _
  | succ k ih =>
    obtain ⟨D,y,p⟩ := ih (by omega)
    have big := sums_finite p.finite N
    have f₁ := finite_mix (fun z x : G => z-x) f big
    have f₂ := finite_mix (fun z x : G => y-z-x) f big
    obtain ⟨L,a,l⟩ := new_line r b (f₁.union f₂)
    have left : D ⊆ D ∪ L := fun _ m => .inl m
    have right : L ⊆ D ∪ L := fun _ m => .inr m
    have ap := sum_one.mpr (right l.member)
    refine ⟨D ∪ L,y+a,p.finite.union l.finite,left p.zero,?_,?_,?_,?_⟩
    · intro n hn z zf w
      obtain ⟨i,j,x,t,d,s,u,v⟩ := sum_split w
      have cap' : i ≤ N := by omega
      have tz : t = 0 := l.apart _ (l.sum v) (.inl
        ⟨z,zf,x,pad_zero p.zero u cap',by rw [← s]; exact add_sub_cancel_left _ _⟩)
      rw [← s,tz,add_zero] at zf ⊢
      exact p.separate i cap' x zf u
    · intro n hn z zf w
      obtain ⟨i,j,x,t,d,s,u,v⟩ := sum_split w
      have cap' : i ≤ N := by omega
      have ts : y-z-x = t-a := by
        calc
          _ = (y+a-z)-x-a := by abel
          _ = t-a := by rw [← s,add_sub_cancel_left]
      have tt : t-a = 0 := l.apart _ (l.back t (l.sum v)) (.inr
        ⟨z,zf,x,pad_zero p.zero u cap',ts⟩)
      have nz : j ≠ 0 := by
        intro e
        subst j
        exact l.nonzero ((sub_eq_zero.mp tt).symm.trans (sum_zero.mp v))
      have m : y-z = x := sub_eq_zero.mp (ts.trans tt)
      exact p.distance i (by omega) z zf (m.symm ▸ u)
    · rintro z (m | m)
      · rw [add_right_comm]
        exact sum_add (sum_mono (p.absorb z m) left) ap
      · have u := p.absorb 0 p.zero
        rw [add_zero] at u
        rw [add_assoc]
        exact sum_add (sum_mono u left) (sum_one.mpr (right (l.plus _ l.member _ m)))
    · rw [show y+a+(y+a) = y+y+(a+a) by ac_rfl]
      exact sum_add (sum_mono p.pair left)
        (sum_one.mpr (right (l.plus _ l.member _ l.member)))

theorem isolated_exists [Infinite G] (r : Regular G) (f : F.Finite)
    (big : 2 ≤ d) (cap : d ≤ N) : ∃ D y, Isolated F N d D y := by
  by_cases b : FiniteExponent G
  · obtain ⟨D,y,p⟩ := directions (k:=d+1) (N:=N+1) r b f (by omega)
    exact ⟨D,y,p.finite,p.zero,fun n u => p.separate n (by omega),
      p.distance d (by omega),p.absorb,pad_zero p.zero p.pair (by omega)⟩
  · exact isolated_large r b f big cap

end

section
variable {G : Type u} [AddCommGroup G] {F C D : Set G} {N d h k : Nat}
  {x y a : G} {T U : Nat → Set G}

def Extra (D : Set G) (d : Nat) (y : G) (h : Nat) : Set G :=
  {x | x ∈ Sums D h ∨ (h=d ∧ x=y)}

theorem Isolated.add_extra (e : Isolated F N d D y) (s : x ∈ Sums D h) :
    y+x ∈ Extra D d y (d+h) := by
  cases h with
  | zero =>
    rw [sum_zero.mp s,add_zero y]
    exact .inr ⟨rfl,rfl⟩
  | succ h =>
    obtain ⟨b,r,c,p,rfl⟩ := sum_succ.mp s
    rw [← add_assoc y b c,show d+(h+1) = d+1+h by omega]
    exact .inl (sum_add (e.absorb b r) p)

theorem Isolated.table (e : Isolated F N d D y) (big : 2 ≤ d) : Table (Extra D d y) := by
  refine ⟨?_,?_,.inl (sum_one.mpr e.zero),?_⟩
  · intro h
    apply ((sums_finite e.finite h).union (Set.finite_singleton y)).subset
    exact fun _ p => Or.imp_right And.right p
  · intro z
    exact ⟨fun p => sum_zero.mp (p.resolve_right fun q => by have := q.1; omega),
      fun p => .inl (sum_zero.mpr p)⟩
  · intro i j x z p q
    rcases p with p | ⟨rfl,rfl⟩ <;> rcases q with q | ⟨rfl,rfl⟩
    · exact .inl (sum_add p q)
    · rw [add_comm x z,Nat.add_comm]
      exact e.add_extra p
    · exact e.add_extra q
    · exact .inl e.pair

theorem extra_one (D : Set G) (y : G) (big : 2 ≤ d) : Extra D d y 1 = D := by
  apply Set.ext
  intro z
  exact ⟨fun p => sum_one.mp (p.resolve_right fun q => by have := q.1; omega),
    fun p => .inl (sum_one.mpr p)⟩

def Blend (T U : Nat → Set G) (h : Nat) := Plus (T h) (U h)

theorem blend_table (t : Table T) (u : Table U) : Table (Blend T U) := by
  refine ⟨fun h => finite_mix _ (t.finite h) (u.finite h),?_,
    ⟨0,t.zero,0,u.zero,add_zero _⟩,?_⟩
  · intro z
    constructor
    · rintro ⟨a,p,b,q,rfl⟩
      rw [(t.base _).mp p,(u.base _).mp q]
      exact add_zero _
    · rintro rfl
      exact ⟨0,t.neutral _,0,u.neutral _,add_zero _⟩
  · rintro i j _ _ ⟨a,p,b,q,rfl⟩ ⟨c,r,d,s,rfl⟩
    exact ⟨a+c,t.plus _ _ _ _ p r,b+d,u.plus _ _ _ _ q s,by ac_rfl⟩

theorem blend_clean (t : Clean T h) (u : Clean U h) : Clean (Blend T U) h := by
  rintro _ ⟨a,p,b,q,rfl⟩
  exact sum_mix.mpr ⟨a,t a p,b,u b q,rfl⟩

def Protected (T : Nat → Set G) (N : Nat) := T N ∪ Mix (fun a b => a-b) (T N) (T N)

theorem Table.protected (t : Table T) (N : Nat) : (Protected T N).Finite :=
  (t.finite N).union (finite_mix _ (t.finite N) (t.finite N))

/-- Isolation defeats any representation of the new witness using the older
core, and keeps all earlier failures visible at once. -/
theorem combined_bad (t : Table T) (big : 2 ≤ d) (cap : d ≤ N)
    (e : Isolated (Protected T N) N d D y) :
    ¬ Clean (Blend T (Extra D d y)) d := by
  intro g
  have s := g y ⟨0,t.neutral _,y,.inr ⟨rfl,rfl⟩,zero_add _⟩
  change y ∈ Sums (Plus (T 1) (Extra D d y 1)) d at s
  rw [extra_one D y big] at s
  obtain ⟨a,p,b,q,rfl⟩ := sum_mix.mp s
  apply e.gap a (.inl (t.raise (t.sums p) cap))
  rw [add_sub_cancel_left]
  exact q

theorem combined_reflect (t : Table T) (big : 2 ≤ d) (cap : h ≤ N)
    (e : Isolated (Protected T N) N d D y) (g : Clean (Blend T (Extra D d y)) h) :
    Clean T h := by
  intro z p
  have s := g z ⟨z,p,0,(e.table big).neutral _,add_zero _⟩
  change z ∈ Sums (Plus (T 1) (Extra D d y 1)) h at s
  rw [extra_one D y big] at s
  obtain ⟨a,r,b,q,v⟩ := sum_mix.mp s
  have s0 := e.separate h cap b (.inr
    ⟨z,t.raise p cap,a,t.raise (t.sums r) cap,by rw [← v]; exact add_sub_cancel_left _ _⟩) q
  rw [← v,s0,add_zero]
  exact r

theorem combined_preserve (big : 2 ≤ d) (ne : h ≠ d) (p : Clean T h) (D : Set G) (y : G) :
    Clean (Blend T (Extra D d y)) h := by
  apply blend_clean p
  intro z q
  rw [extra_one D y big]
  exact q.resolve_right (fun b => ne b.1)

def Trivial (G : Type u) [AddCommGroup G] (_ : Nat) : Set G := {0}

theorem trivial_table (G : Type u) [AddCommGroup G] : Table (Trivial G) := by
  refine ⟨fun _ => Set.finite_singleton _,fun _ => Iff.rfl,rfl,?_⟩
  intro i j x y p q
  change x=0 at p
  change y=0 at q
  rw [p,q,add_zero]
  rfl

theorem table_prefix [Infinite G] (r : Regular G) (X : Nat → Prop) (one : X 1) (N : Nat) :
    ∃ T : Nat → Set G, Table T ∧ ∀ h, 0 < h → (Clean T h ↔ (h ≤ N → X h)) := by
  induction N with
  | zero =>
    refine ⟨Trivial G,trivial_table G,fun h p => ⟨fun _ l => by omega,?_⟩⟩
    intro _ z b
    change z=0 at b
    rw [b]
    exact pad_zero (trivial_table G).zero (sums_zero _) (by omega)
  | succ N ih =>
    obtain ⟨T,t,v⟩ := ih
    by_cases yes : X (N+1)
    · refine ⟨T,t,?_⟩
      intro h hp
      rw [v h hp]
      constructor
      · intro s le
        by_cases e : h=N+1
        · exact e.symm ▸ yes
        · exact s (by omega)
      · exact fun s le => s (by omega)
    have big : 2 ≤ N+1 := by
      by_cases e : N=0
      · subst N
        exact False.elim (yes one)
      · omega
    obtain ⟨D,y,e⟩ := isolated_exists r (t.protected (N+1)) big (Nat.le_refl _)
    refine ⟨_,blend_table t (e.table big),?_⟩
    intro h hp
    constructor
    · intro g le
      by_cases u : h=N+1
      · subst h
        exact False.elim (combined_bad t big (Nat.le_refl _) e g)
      · exact (v h hp).mp (combined_reflect t big le e g) (by omega)
    · intro s
      have ne : h ≠ N+1 := by
        intro f
        subst h
        exact yes (s (Nat.le_refl _))
      exact combined_preserve big ne ((v h hp).mpr fun u => s (by omega)) D y

end

section
variable {G : Type u} [AddCommGroup G] {T : Nat → Set G} {w : Nat → G}
  {X : Nat → Prop} {N h k : Nat} {x : G}

/-- Above the last order that must succeed, keep finitely many ordinary
letters in each row and add one more forbidden value per order. -/
def Letters (T : Nat → Set G) (w : Nat → G) (h : Nat) : Set G :=
  T h ∪ (w '' upto h)

def Truncated (T : Nat → Set G) (w : Nat → G) (N h : Nat) : Set G :=
  if h ≤ N then T h else Sums (Letters T w h) h

theorem in_letters (t : Table T) (le : h ≤ k) (p : x ∈ Truncated T w N h) :
    x ∈ Sums (Letters T w k) h := by
  have zero : 0 ∈ Letters T w k := .inl (t.neutral _)
  unfold Truncated at p
  split at p
  · by_cases hz : h=0
    · subst h
      exact sum_zero.mpr ((t.base _).mp p)
    · exact pad_zero zero (sum_one.mpr (.inl (t.raise p le))) (by omega)
  · apply sum_mono p
    rintro z (u | ⟨i,e,rfl⟩)
    · exact .inl (t.raise u le)
    · exact .inr ⟨i,Nat.le_trans e le,rfl⟩

theorem truncate_table (t : Table T) (cap : 1 ≤ N) (w : Nat → G) :
    Table (Truncated T w N) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    unfold Truncated
    split
    · exact t.finite h
    · exact sums_finite ((t.finite h).union ((upto_fin h).image w)) h
  · intro z
    rw [Truncated,ite_eq_left (by omega)]
    exact t.base _
  · rw [Truncated,ite_eq_left cap]
    exact t.zero
  · intro i j x y p q
    by_cases h : i+j ≤ N
    · rw [Truncated,ite_eq_left h]
      rw [Truncated,ite_eq_left (by omega)] at p q
      exact t.plus _ _ _ _ p q
    · rw [Truncated,ite_eq_right h]
      exact sum_add (in_letters t (by omega) p) (in_letters t (by omega) q)

theorem display_finite [Infinite G] (r : Regular G) (one : X 1)
    (b : ∀ h, N ≤ h → ¬ X h) : ∃ T : Nat → Set G, Table T ∧ Displays T X := by
  let M := N+1
  have m : 1 ≤ M := by unfold M; omega
  obtain ⟨T,t,s⟩ := table_prefix r X one M
  have pick : ∀ h, ∃ z, z ∉ Sums (T 1) h := by
    intro h
    obtain ⟨z,_,p⟩ := Set.infinite_univ.exists_notMem_finite (sums_finite (t.finite 1) h)
    exact ⟨z,p⟩
  let w := fun h => (pick h).choose
  refine ⟨_,truncate_table t m w,?_⟩
  intro h pos
  by_cases p : h ≤ M
  · have exacts : Clean (Truncated T w M) h ↔ Clean T h := by
      unfold Clean
      rw [Truncated,ite_eq_left p,Truncated,ite_eq_left m]
    rw [exacts,s h pos]
    exact ⟨fun y _ => y,fun g => g p⟩
  · constructor
    · exact fun y => False.elim (b h (by unfold M at p; omega) y)
    · intro g
      have mark : w h ∈ Truncated T w M h := by
        rw [Truncated,ite_eq_right p]
        have z : 0 ∈ Letters T w h := .inl (t.neutral _)
        exact pad_zero z (sum_one.mpr (.inr ⟨h,Nat.le_refl _,rfl⟩)) pos
      have q := g (w h) mark
      rw [Truncated,ite_eq_left m] at q
      exact False.elim ((pick h).choose_spec q)

theorem display_cofinite [Infinite G] (r : Regular G) (one : X 1)
    (b : ∀ h, N ≤ h → X h) : ∃ T : Nat → Set G, Table T ∧ Displays T X := by
  obtain ⟨T,t,s⟩ := table_prefix r X one N
  refine ⟨T,t,?_⟩
  intro h pos
  rw [s h pos]
  refine ⟨fun y _ => y,?_⟩
  intro q
  rcases Nat.le_total h N with a | a
  · exact q a
  · exact b h a

theorem display_exists [Infinite G] (r : Regular G) (one : X 1)
    (f : ProductIntersections.Stability.FiniteOrCofinite X) :
    ∃ T : Nat → Set G, Table T ∧ Displays T X := by
  rcases f with ⟨_,b⟩ | ⟨_,b⟩
  · exact display_finite r one b
  · exact display_cofinite r one b

end

section
open ProductIntersections
variable {G : Type u} [AddCommGroup G] {C : Set G} {X : Nat → Prop} {Q : Type v}

def additive (G : Type u) [AddCommGroup G] : SemigroupOn G :=
  ⟨(· + ·),add_assoc⟩

def Allowed (X : Nat → Prop) : Prop :=
  ¬ X 0 ∧ X 1 ∧ Stability.FiniteOrCofinite X

theorem positive_shape {A : Q → Family G} (f : C.Finite) (b : C.Nonempty)
    (r : Stability.WithCore (fun z => z ∈ C) A)
    (s : ∀ h, X h ↔ 0 < h ∧ ∀ x, Word (· + ·) (fun z => z ∈ C) h x ↔
      ∀ q, Word (· + ·) (A q) h x) : Allowed X := by
  obtain ⟨a,ca⟩ := b
  refine ⟨fun z => Nat.lt_irrefl 0 (((s 0).mp z).1),
    (s 1).mpr ⟨by omega,?_⟩,?_⟩
  · intro x
    exact ⟨fun p q => Word.one.mpr ((r _).mp (Word.one.mp p) q),
      fun p => Word.one.mpr ((r _).mpr fun q => Word.one.mp (p q))⟩
  · have comm : Stability.Commute (additive G) (fun z => z ∈ C) := fun x y _ _ => add_comm x y
    have inj : Stability.Cancel (additive G) a := fun _ _ p => add_right_cancel p
    have small : ∃ L : List G, ∀ z, z ∈ C → z ∈ L :=
      ⟨f.toFinset.toList,fun _ p => Finset.mem_toList.mpr (f.mem_toFinset.mpr p)⟩
    apply Stability.finite_or_cofinite comm ca inj small r
    intro h p
    exact ⟨fun y x => (((s h).mp y).2 x).symm,
      fun y => (s h).mpr ⟨p,fun x => (y x).symm⟩⟩

theorem Chain.original {A : Nat → Set G} (a : Chain C X A) (zero : ¬ X 0) :
    InFamily (additive G) (fun z => z ∈ C) X := by
  let B : Nat → Family G := fun n z => z ∈ A n
  have dec : Decreasing B := by
    intro i j h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    induction k with
    | zero => exact fun _ u => u
    | succ k ih => exact fun z u => ih (by omega) z ((a.strict (i+k)).1 u)
  apply in_family_iff.mpr
  refine ⟨zero,B,⟨dec,fun q => ⟨q,Nat.le_refl _,(a.strict q).2⟩⟩,a.core,?_⟩
  intro h p
  rw [a.orders h p]
  have all : ∀ z, (∀ n, Word (additive G).op (B n) h z) ↔
      ∀ n, z ∈ Sums (A n) h :=
    fun z => ⟨fun t n => (word_iff p).mp (t n),fun t n => (word_iff p).mpr (t n)⟩
  exact ⟨fun g z => (all z).trans ((g z).trans (word_iff p).symm),
    fun g z => (all z).symm.trans ((g z).trans (word_iff p))⟩

theorem realizes_allowed (G : Type u) [AddCommGroup G] [Infinite G] (s : Allowed X) :
    ∃ C : Set G, C.Finite ∧ 0 ∈ C ∧ InFamily (additive G) (fun z => z ∈ C) X := by
  obtain ⟨H,hi,r⟩ := kernel_regular (G:=G)
  obtain ⟨T,t,d⟩ := display_exists r s.2.1 s.2.2
  obtain ⟨A,a⟩ := t.realize r d
  let f := H.subtype
  have inj : Function.Injective f := fun _ _ e => Subtype.ext e
  exact ⟨f '' T 1,(t.finite 1).image f,⟨0,t.zero,f.map_zero⟩,
    (a.map inj).original s.1⟩

theorem finite_nat_iff {Y : Set Nat} : Y.Finite ↔ ∃ N, ∀ n, N ≤ n → n ∉ Y := by
  constructor
  · intro f
    induction Y, f using Set.Finite.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert a Y _ _ ih =>
      obtain ⟨N,g⟩ := ih
      refine ⟨N+a+1,?_⟩
      rintro n ge (e | p)
      · change n=a at e
        omega
      · exact g n (by omega) p
  · rintro ⟨N,g⟩
    exact (Set.finite_lt_nat N).subset (fun n p => Nat.lt_of_not_ge (fun le => g n le p))

theorem allowed_iff (Y : Set Nat) :
    Allowed (fun n => n ∈ Y) ↔ 0 ∉ Y ∧ 1 ∈ Y ∧ (Y.Finite ∨ Yᶜ.Finite) := by
  rw [finite_nat_iff,finite_nat_iff]
  simp only [Allowed,Stability.FiniteOrCofinite,Set.mem_compl_iff,not_not]

/-- In every fixed infinite abelian group, the union over nonempty finite
prescribed cores of the spectrum families in Problem 6 is exactly the finite
and cofinite sets of positive orders containing 1. -/
theorem finite_core_spectra (G : Type u) [AddCommGroup G] [Infinite G] (Y : Set Nat) :
    (∃ C : Set G, C.Finite ∧ C.Nonempty ∧
      InFamily (additive G) (fun z => z ∈ C) (fun n => n ∈ Y)) ↔
    0 ∉ Y ∧ 1 ∈ Y ∧ (Y.Finite ∨ Yᶜ.Finite) := by
  rw [← allowed_iff]
  constructor
  · rintro ⟨C,f,b,A,_,r,s⟩
    exact positive_shape f b (fun z => (r z).symm) s
  · intro p
    obtain ⟨C,f,z,a⟩ := realizes_allowed G p
    exact ⟨C,f,⟨0,z⟩,a⟩

/-- The answer remains the same for arbitrary families, without monotonicity,
on any infinite index set Q, as in Problem 2. -/
theorem finite_core_indexed (G : Type u) [AddCommGroup G] [Infinite G] (Y : Set Nat)
    (inf : General.InfiniteType Q) :
    (∃ C : Set G, C.Finite ∧ C.Nonempty ∧
      General.InFamily Q (additive G) (fun z => z ∈ C) (fun n => n ∈ Y)) ↔
    0 ∉ Y ∧ 1 ∈ Y ∧ (Y.Finite ∨ Yᶜ.Finite) := by
  constructor
  · rintro ⟨C,f,b,A,_,r⟩
    exact (allowed_iff Y).mp (positive_shape f b r.core r.orders)
  · intro p
    obtain ⟨C,f,b,A,a,r,s⟩ := (finite_core_spectra G Y).mpr p
    have cover : Covered (fun z => z ∈ C) :=
      ⟨fun _ => f.toFinset.toList,fun _ e => ⟨0,Finset.mem_toList.mpr (f.mem_toFinset.mpr e)⟩⟩
    have big : General.InfiniteType Nat := by
      intro F
      obtain ⟨n,_,u⟩ := Set.infinite_univ.exists_notMem_finite (List.finite_toSet F)
      exact ⟨n,True.intro,u⟩
    refine ⟨C,f,b,(General.countable_core big inf cover).mp ?_⟩
    exact ⟨A,a.2.1,fun z => (r z).symm,s⟩

end

#print axioms finite_core_spectra
#print axioms finite_core_indexed
#print axioms positive_shape
#print axioms realizes_allowed
#print axioms kernel_regular
#print axioms fresh_packet
#print axioms Table.realize
#print axioms isolated_exists
#print axioms table_prefix
#print axioms display_exists

end AbelianSpectra
