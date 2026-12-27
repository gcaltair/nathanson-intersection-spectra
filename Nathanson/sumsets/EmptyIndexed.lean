import ExactRows
import IndexedFiniteCore

/-!
# Empty intersection in an infinite abelian group: arbitrary families

Only the finite-image scalar e and its finite image E matter. Apart
from the all-successful case, the failure set is exactly characterized
using a family of nonempty subsets of E and their common sum lengths.

This treats the optional empty member of the arbitrary family explicitly.
The decreasing counterpart is Exact.empty_chain in ExactRows.
-/

set_option autoImplicit false
namespace AbelianSpectra
namespace Empty
open ProductIntersections
universe u v

section
variable {G : Type u} [AddCommGroup G] {X : Nat → Prop} {e h i j : Nat}
  {Q : Type v} {I : Set (Set G)} {D : Set G} {x : G}

def Common (I : Set (Set G)) (h : Nat) := ∃ x, ∀ D ∈ I, x ∈ Sums D h

structure Profile (e : Nat) (X : Nat → Prop) (I : Set (Set G)) : Prop where
  exists_set : I.Nonempty
  sets : ∀ D ∈ I, D.Nonempty ∧ D ⊆ multiples G e
  images : ∀ h, ¬ X h → Common I h
  force : ∀ h, Common I h → ¬ X (e*h)

def AllSuccess (X : Nat → Prop) := ∀ h, 0 < h → X h

theorem required (e : Nat) (q₀ : Q)
    (family : General.InFamily Q (additive G) (fun _ => False) X) :
    Exact.AdditiveFailures X ∧ (AllSuccess X ∨ ∃ I : Set (Set G), Profile e X I) := by
  obtain ⟨P,_,r⟩ := family
  refine ⟨Exact.additive_required r,?_⟩
  by_cases t : AllSuccess X
  · exact .inl t
  have hit : ∃ h, 0 < h ∧ ¬ X h :=
    Classical.byContradiction fun no => t (fun h p => Classical.byContradiction
      (fun b => no ⟨h,p,b⟩))
  obtain ⟨h,hp,fail⟩ := hit
  obtain ⟨x,p⟩ := (Exact.fails r _).mp fail
  let A := fun q => {z | P q z}
  let R := fun q => Compression.Image e (A q)
  let I := Set.range R
  refine .inr ⟨I,⟨R q₀,q₀,rfl⟩,?_,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    refine ⟨?_,Compression.image_subset _ _⟩
    cases h with
    | zero => omega
    | succ h =>
      obtain ⟨a,g,_⟩ := sum_succ.mp (p q)
      exact ⟨_,a,g,rfl⟩
  · intro k bad
    obtain ⟨z,v⟩ := (Exact.fails r _).mp bad
    refine ⟨e • z,?_⟩
    rintro _ ⟨q,rfl⟩
    exact sum_mono (scalar_sum (e:=e) (V:=R q) (fun a w => ⟨a,w,rfl⟩)
      (v q)) Set.inter_subset_left
  · rintro k ⟨z,v⟩
    apply (Exact.fails r _).mpr
    refine ⟨z,?_⟩
    intro q
    have lift : ∀ n y, y ∈ Sums (R q) n → y ∈ Sums (A q) (e*n) := by
      intro n
      induction n with
      | zero =>
        intro y u
        rw [Nat.mul_zero]
        exact sum_zero.mpr (sum_zero.mp u)
      | succ n ih =>
        intro y u
        obtain ⟨_,⟨a,g,rfl⟩,b,w,rfl⟩ := sum_succ.mp u
        rw [Nat.mul_succ,Nat.add_comm]
        exact sum_add (sum_repeat e g) (ih _ w)
    exact lift _ _ (v _ ⟨q,rfl⟩)

theorem repeated (s : Exact.AdditiveFailures X) (p : i=0 ∨ ¬ X h) :
    ¬ X (h*i) := by
  rcases p with rfl | g
  · rw [Nat.mul_zero]
    exact s.zero
  · induction i with
    | zero => rw [Nat.mul_zero]; exact s.zero
    | succ i ih => rw [Nat.mul_succ]; exact s.plus _ _ ih g

theorem repeat_sum (j : Nat) (p : x ∈ Sums D h) : j • x ∈ Sums D (h*j) := by
  induction j with
  | zero => rw [zero_nsmul,Nat.mul_zero]; exact sums_zero _
  | succ j ih => rw [succ_nsmul,Nat.mul_succ]; exact sum_add ih p

theorem scalar_closed (p : x ∈ Sums (multiples G e) h) : x ∈ multiples G e := by
  induction h generalizing x with
  | zero => exact ⟨0,(nsmul_zero _).trans (sum_zero.mp p).symm⟩
  | succ h ih =>
    obtain ⟨_,⟨a,rfl⟩,b,t,rfl⟩ := sum_succ.mp p
    obtain ⟨z,rfl⟩ := ih t
    exact ⟨a+z,nsmul_add _ _ _⟩

theorem Profile.lift (p : Profile e X I) (h : Nat) :
    ∃ a, ¬ X h → ∀ D ∈ I, e • a ∈ Sums D h := by
  by_cases b : ¬ X h
  · obtain ⟨x,r⟩ := p.images h b
    obtain ⟨D,t⟩ := p.exists_set
    obtain ⟨a,g⟩ := scalar_closed (sum_mono (r D t) (p.sets D t).2)
    refine ⟨a,fun _ F f => ?_⟩
    change e • a = x at g
    rw [g]
    exact r F f
  · exact ⟨0,fun u => False.elim (b u)⟩

end

section
variable {G : Type u} [AddCommGroup G] {X : Nat → Prop} {e h i j : Nat}
  {I : Set (Set G)} {U : Set G} {x a b : G}

/-- A new letter is independent of the finite previous span, modulo e. -/
def Independent (e : Nat) (U : Set G) (x : G) :=
  ∀ i j : Nat, ∀ a ∈ Indexed.Span U, ∀ b ∈ Indexed.Span U,
    i • x+a=j • x+b → i%e=j%e

theorem residue_equal (m : Modulus G e) (hi : i < e) (_hj : j < e) (le : j ≤ i)
    (k : ∀ t : Kernel G e, i • t = j • t) : i=j := by
  obtain ⟨n,t⟩ := m.difference le k
  by_cases r : n=0
  · rw [r,Nat.mul_zero,Nat.add_zero] at t
    exact t
  · have := Nat.le_mul_of_pos_right e (show 0 < n by omega)
    omega

theorem reduce_count (s : multiples G e ⊆ U) (x a : G) (p : a ∈ Indexed.Span U) (i : Nat) :
    ∃ a' ∈ Indexed.Span U, i • x+a = (i%e) • x+a' := by
  have v : e • x ∈ U := s ⟨x,rfl⟩
  have w : (i/e) • (e • x) ∈ Indexed.Span U := ⟨_,sum_repeat (i/e) v⟩
  refine ⟨_,Indexed.span_add w p,?_⟩
  rw [← add_assoc,← mul_nsmul,← add_nsmul,Nat.mod_add_div]

theorem independent_lift [Infinite G] (m : Modulus G e) (ep : 0 < e)
    (f : U.Finite) (s : multiples G e ⊆ U) (v : G) :
    ∃ x, e • x = e • v ∧ Independent e U x := by
  have fin := Indexed.span_finite m ep f
  obtain ⟨x,_,eq,g⟩ := m.avoid_coset (finite_mix (fun a b : G => a-b) fin fin) e v
  refine ⟨x,eq,?_⟩
  intro i j a u b v q
  obtain ⟨a',ua,t⟩ := reduce_count s x a u i
  obtain ⟨b',ub,r⟩ := reduce_count s x b v j
  rw [t,r] at q
  have idiff : b'-a' = (i%e) • x-(j%e) • x := by
    calc
      _ = ((j%e) • x + b') - ((j%e) • x + a') := by abel
      _ = (i%e) • x-(j%e) • x := by rw [← q]; abel
  have hi := Nat.mod_lt i ep
  have hj := Nat.mod_lt j ep
  have k := g (i%e) (j%e) hi.le hj.le ⟨b',ub,a',ua,idiff⟩
  rcases Nat.le_total (j%e) (i%e) with le | le
  · exact residue_equal m hi hj le k
  · exact (residue_equal m hj hi le (fun t => (k t).symm)).symm

structure Free (e : Nat) (X : Nat → Prop) (I : Set (Set G)) (w : Nat → G)
    (U : Nat → Set G) : Prop where
  finite : ∀ n, (U n).Finite
  start : ∀ n, multiples G e ⊆ U n
  grow : ∀ n, U n ⊆ U (n+1)
  add : ∀ n, w n ∈ U (n+1)
  indep : ∀ n, Independent e (U n) (w n)
  image : ∀ n, ¬ X (n+1) → ∀ D ∈ I, e • w n ∈ Sums D (n+1)

theorem free_exists [Infinite G] (m : Modulus G e) (ep : 0 < e) (p : Profile e X I) :
    ∃ w U, Free e X I w U := by
  let Space := {U : Set G // U.Finite ∧ multiples G e ⊆ U}
  have choice : ∀ (n : Nat) (U : Space), ∃ x, Independent e U.val x ∧
      (¬ X (n+1) → ∀ D ∈ I, e • x ∈ Sums D (n+1)) := by
    intro n U
    obtain ⟨v,a⟩ := p.lift (n+1)
    obtain ⟨x,eq,u⟩ := independent_lift m ep U.property.1 U.property.2 v
    exact ⟨x,u,fun b D d => eq.symm ▸ a b D d⟩
  let choose := fun n U => (choice n U).choose
  let next := fun n (U : Space) => (⟨insert (choose n U) U.val,
    U.property.1.insert _,fun _ p => .inr (U.property.2 p)⟩ : Space)
  let B : Nat → Space := Nat.rec ⟨multiples G e,m.finite,Set.Subset.rfl⟩ next
  exact ⟨fun n => choose n (B n),fun n => (B n).val,fun n => (B n).property.1,
    fun n => (B n).property.2,fun _ _ q => .inr q,fun _ => .inl rfl,
    fun n => (choice _ (B n)).choose_spec.1,fun n => (choice _ (B n)).choose_spec.2⟩

end

section
variable {G : Type u} [AddCommGroup G] {X : Nat → Prop} {e h k i j n : Nat}
  {I : Set (Set G)} {U : Nat → Set G} {w : Nat → G} {D : Set G} {x y : G}

/-- The initial generators are (e,d) for d in D. At stage n+1, add
(n+1,w n) if and only if this length is required to fail. -/
def Stage (e : Nat) (X : Nat → Prop) (w : Nat → G) (D : Set G) : Nat → Nat → Set G
  | 0,k => {x | ∃ j, e*j=k ∧ x ∈ Sums D j}
  | n+1,k => {x | ∃ j l a, (j=0 ∨ ¬ X (n+1)) ∧ (n+1)*j+l=k ∧
      a ∈ Stage e X w D n l ∧ j • w n+a=x}

theorem stage_up (p : x ∈ Stage e X w D n h) : x ∈ Stage e X w D (n+1) h :=
  ⟨0,h,x,.inl rfl,by rw [Nat.mul_zero,Nat.zero_add],p,by rw [zero_nsmul,zero_add]⟩

theorem stage_mono (p : x ∈ Stage e X w D i h) (le : i ≤ j) : x ∈ Stage e X w D j h := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  induction k with
  | zero => exact p
  | succ k ih => exact stage_up (ih (by omega))

theorem initial (j : Nat) (p : x ∈ Sums D j) : x ∈ Stage e X w D n (e*j) :=
  stage_mono (i:=0) ⟨j,rfl,p⟩ (Nat.zero_le _)

theorem neutral : (0:G) ∈ Stage e X w D n 0 := by
  have v : (0:G) ∈ Stage e X w D n (e*0) := initial _ (sums_zero D)
  rwa [Nat.mul_zero] at v

theorem stage_add (p : x ∈ Stage e X w D n h) (q : y ∈ Stage e X w D n k) :
    x+y ∈ Stage e X w D n (h+k) := by
  induction n generalizing h k x y with
  | zero =>
    obtain ⟨i,rfl,a⟩ := p
    obtain ⟨j,rfl,b⟩ := q
    exact ⟨i+j,Nat.mul_add _ _ _,sum_add a b⟩
  | succ n ih =>
    obtain ⟨i,l,a,g,rfl,u,rfl⟩ := p
    obtain ⟨j,r,b,t,rfl,v,rfl⟩ := q
    refine ⟨i+j,l+r,a+b,?_,?_,ih u v,?_⟩
    · rcases g with g | g
      · rcases t with t | t
        · exact .inl (by omega)
        · exact .inr t
      · exact .inr g
    · rw [Nat.mul_add]; omega
    · rw [add_nsmul]; ac_rfl

theorem stage_span (f : Free e X I w U) (d : D ⊆ multiples G e)
    (p : x ∈ Stage e X w D n h) : x ∈ Indexed.Span (U n) := by
  induction n generalizing x h with
  | zero =>
    obtain ⟨j,_,s⟩ := p
    exact ⟨j,sum_mono s (Set.Subset.trans d (f.start _))⟩
  | succ n ih =>
    obtain ⟨j,l,a,_,_,t,rfl⟩ := p
    exact Indexed.span_add ⟨_,sum_repeat j (f.add n)⟩ (Indexed.span_mono (f.grow n) (ih t))

theorem stage_finite (m : Modulus G e) (ep : 0 < e) (f : Free e X I w U)
    (d : D ⊆ multiples G e) (n h : Nat) : (Stage e X w D n h).Finite :=
  (Indexed.span_finite m ep (f.finite n)).subset fun _ a => stage_span f d a

theorem stage_image (f : Free e X I w U) (d : D ∈ I)
    (p : x ∈ Stage e X w D n h) : e • x ∈ Sums D h := by
  induction n generalizing h x with
  | zero =>
    obtain ⟨j,rfl,s⟩ := p
    rw [Nat.mul_comm]
    exact repeat_sum e s
  | succ n ih =>
    obtain ⟨j,l,a,v,rfl,t,rfl⟩ := p
    rw [nsmul_add]
    apply sum_add _ (ih t)
    rcases v with rfl | v
    · rw [zero_nsmul,nsmul_zero,Nat.mul_zero]
      exact sums_zero _
    · rw [← mul_nsmul,Nat.mul_comm j e,mul_nsmul]
      exact repeat_sum j (f.image n v D d)

theorem stage_witness (p : ¬ X (n+1)) : w n ∈ Stage e X w D (n+1) (n+1) :=
  ⟨1,0,0,.inr p,by rw [Nat.mul_one,Nat.add_zero],neutral,by rw [one_nsmul,add_zero]⟩

def Full (e : Nat) (X : Nat → Prop) (w : Nat → G) (D : Set G) (h : Nat) :=
  Stage e X w D h h

theorem empty_first (ep : 2 ≤ e) (one : X 1) (w : Nat → G) (D : Set G) :
    Full e X w D 1 = ∅ := by
  apply Set.ext
  intro x
  refine ⟨?_,fun u => False.elim u⟩
  intro p
  obtain ⟨j,l,a,v,r,t,_⟩ := p
  obtain ⟨i,u,_⟩ := t
  have jzero : j=0 := v.resolve_right (fun q => q one)
  subst j
  rw [Nat.mul_zero,Nat.zero_add] at r
  by_cases z : i=0
  · subst i
    rw [Nat.mul_zero] at u
    omega
  · have := Nat.le_mul_of_pos_right e (show 0 < i by omega)
    omega

theorem full_ready (m : Modulus G e) (ep : 0 < e) (f : Free e X I w U)
    (p : Profile e X I) (d : D ∈ I) : Exact.Ready (Full e X w D) e := by
  have sub := (p.sets D d).2
  obtain ⟨z,g⟩ := (p.sets D d).1
  have at_e : D ⊆ Full e X w D e := by
    intro y t
    have v : y ∈ Stage e X w D e (e*1) := initial _ (sum_one.mpr t)
    rwa [Nat.mul_one] at v
  refine ⟨⟨fun h => stage_finite m ep f sub h h,?_,?_⟩,⟨z,at_e g,sub g⟩,?_⟩
  · intro y
    refine ⟨?_,fun q => q.symm ▸ neutral⟩
    rintro ⟨j,r,v⟩
    have hz : j=0 := by
      rcases Nat.mul_eq_zero.mp r with a | a
      · omega
      · exact a
    subst j
    exact sum_zero.mp v
  · intro i j x y u v
    exact stage_add (stage_mono u (by omega : i ≤ i+j)) (stage_mono v (by omega : j ≤ i+j))
  · intro h x t
    exact sum_mono (stage_image f d t) (fun _ u => ⟨at_e u,sub u⟩)

end

section
variable {G : Type u} [AddCommGroup G] {X : Nat → Prop} {e h k i j n : Nat}
  {I : Set (Set G)} {U : Nat → Set G} {w : Nat → G} {D : Set G} {x a : G}

/-- Remove the common remainder of the newest coefficient. Excess full
multiples of e can be paid for entirely with generators (e,d). -/
theorem peel (f : Free e X I w U) (d : D ∈ I) (u : j=0 ∨ ¬ X (n+1))
    (t : (n+1)*j+k=h) (v : a ∈ Stage e X w D n k) (r : j • w n+a=x) :
    x - (j%e) • w n ∈ Stage e X w D n (h-(n+1)*(j%e)) := by
  rcases u with rfl | y
  · rw [Nat.mul_zero,Nat.zero_add] at t
    rw [zero_nsmul,zero_add] at r
    rw [← r,← t,Nat.zero_mod,zero_nsmul,sub_zero,Nat.mul_zero,Nat.sub_zero]
    exact v
  · have b : (j/e) • (e • w n) ∈ Stage e X w D n (e*((n+1)*(j/e))) :=
      initial _ (repeat_sum (j/e) (f.image n y D d))
    have eq : x - (j%e) • w n = (j/e) • (e • w n)+a := by
      calc
        _ = ((j%e+e*(j/e)) • w n+a) - (j%e) • w n := by rw [Nat.mod_add_div,r]
        _ = _ := by rw [add_nsmul,mul_nsmul]; abel
    have length : h-(n+1)*(j%e) = e*((n+1)*(j/e))+k := by
      have t' : (n+1)*(j%e+e*(j/e))+k=h := by rw [Nat.mod_add_div,t]
      rw [Nat.mul_add,← Nat.mul_assoc (n+1) e,Nat.mul_comm (n+1) e,
        Nat.mul_assoc e (n+1)] at t'
      omega
    rw [eq,length]
    exact stage_add b v

theorem common_stage (ep : 0 < e) (p : Profile e X I) (s : Exact.AdditiveFailures X)
    (f : Free e X I w U) (n : Nat) (v : ∀ D ∈ I, x ∈ Stage e X w D n h) :
    ¬ X h := by
  obtain ⟨D,d⟩ := p.exists_set
  induction n generalizing h x with
  | zero =>
    obtain ⟨j,rfl,_⟩ := v D d
    apply p.force
    refine ⟨x,?_⟩
    intro B b
    obtain ⟨i,t,u⟩ := v B b
    have eq := Nat.eq_of_mul_eq_mul_left ep t
    exact eq ▸ u
  | succ n ih =>
    obtain ⟨i,k,a,q,t,u,r⟩ := v D d
    have base := stage_span f (p.sets D d).2 u
    have r0 : i%e=0 ∨ ¬ X (n+1) := q.imp_left fun hz => by rw [hz,Nat.zero_mod]
    have cap : (n+1)*(i%e) ≤ h :=
      Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)) (by omega)
    have residual : ∀ B ∈ I, x-(i%e) • w n ∈ Stage e X w B n (h-(n+1)*(i%e)) := by
      intro B b
      obtain ⟨j,l,c,g,z,y,eq⟩ := v B b
      have a := f.indep n i j a base c (stage_span f (p.sets B b).2 y) (r.trans eq.symm)
      rw [a]
      exact peel f b g z y eq
    have bad := ih residual
    have a := s.plus _ _ (repeated s r0) bad
    rwa [Nat.add_sub_of_le cap] at a

theorem common_full (ep : 0 < e) (p : Profile e X I) (s : Exact.AdditiveFailures X)
    (f : Free e X I w U) (h : Nat) :
    ¬ X h ↔ ∃ x, ∀ D ∈ I, x ∈ Full e X w D h := by
  constructor
  · intro bad
    cases h with
    | zero => exact ⟨0,fun _ _ => neutral⟩
    | succ h => exact ⟨w h,fun _ _ => stage_witness bad⟩
  · rintro ⟨x,v⟩
    exact common_stage ep p s f h v

end

section
variable {G : Type u} [AddCommGroup G] [Infinite G] {X : Nat → Prop} {e : Nat}
  {Q : Type v} {I : Set (Set G)}

theorem all_possible (inf : General.InfiniteType Q) (s : Exact.AdditiveFailures X)
    (all : AllSuccess X) :
    General.InFamily Q (additive G) (fun _ => False) X := by
  obtain ⟨q,_,_⟩ := inf []
  let A := fun (_ : Q) (_ : G) => False
  have r : General.Realizes (additive G).op (fun _ => False) X A := by
    refine ⟨fun _ => ⟨fun b _ => b,fun p => p q⟩,?_⟩
    intro h
    refine ⟨fun g => ⟨?_,fun z => ⟨fun t _ => t,fun t => t q⟩⟩,fun p => all h p.1⟩
    by_cases hz : h=0
    · subst h
      exact False.elim (s.zero g)
    · omega
  apply r.extend inf
  intro F
  obtain ⟨a,_,t⟩ := Set.infinite_univ.exists_notMem_finite (List.finite_toSet F)
  exact ⟨a,fun g => g,t⟩

theorem profile_sufficient (m : Modulus G e) (inf : General.InfiniteType Q)
    (s : Exact.AdditiveFailures X) (p : Profile e X I) :
    General.InFamily Q (additive G) (fun _ => False) X := by
  by_cases ep : 0 < e
  · have big : 2 ≤ e := by
      by_cases h : e=1
      · subst e
        apply False.elim
        apply Set.infinite_univ (α:=G)
        exact m.finite.subset fun x _ => ⟨x,one_nsmul _⟩
      · omega
    obtain ⟨w,U,f⟩ := free_exists m ep p
    have make : ∀ i : I, ∃ A, Strict A ∧ Persistent A = Full e X w i.val := by
      intro i
      exact (full_ready m ep f p i.property).realize m
    let L := fun i => (make i).choose
    have eq : ∀ i : I, Persistent (L i) = Full e X w i.val := fun i => (make i).choose_spec.2
    have bundle : Compression.Bundle ∅ X L := by
      refine ⟨fun i => (make i).choose_spec.1,?_,?_⟩
      · intro i x
        refine ⟨fun q => False.elim q,?_⟩
        intro t
        have v : x ∈ Persistent (L i) 1 := fun n => sum_one.mpr (t n)
        rwa [eq,empty_first big s.one] at v
      · intro h
        constructor
        · intro g
          have hp : 0 < h := by
            by_cases a : h=0
            · subst h
              exact False.elim (s.zero g)
            · omega
          refine ⟨hp,fun z => ⟨?_,fun t => False.elim (Exact.empty_sum hp t)⟩⟩
          intro a
          apply False.elim
          apply (common_full ep p s f h).mpr _ g
          refine ⟨z,?_⟩
          intro D d
          have t := a ⟨D,d⟩
          rwa [eq] at t
        · rintro ⟨hp,g⟩
          apply Classical.byContradiction
          intro b
          obtain ⟨x,t⟩ := (common_full ep p s f h).mp b
          apply Exact.empty_sum hp ((g x).mp ?_)
          intro i
          rw [eq]
          exact t _ i.property
    obtain ⟨D,d⟩ := p.exists_set
    exact bundle.indexed Set.finite_empty ⟨D,d⟩ inf
  · have ez : e=0 := by omega
    have v := (Exact.empty_chain (X:=X) m).mpr ⟨s,ez.symm ▸ s.zero⟩
    exact Compression.indexed_of_chain (C:=(∅:Set G)) Set.finite_empty inf v

/-- An exact criterion in terms of the finite image E and the modulus e.
In the nontrivial case there must be a profile of nonempty subsets D of E
whose common lengths H satisfy eH ⊆ F ⊆ H, where F is the additive
monoid of failure orders with zero adjoined. -/
theorem empty_indexed (m : Modulus G e) (inf : General.InfiniteType Q) :
    General.InFamily Q (additive G) (fun _ => False) X ↔
    Exact.AdditiveFailures X ∧ (AllSuccess X ∨
      ∃ I ∈ Indexed.Labels G e, Profile e X I) := by
  constructor
  · intro q
    obtain ⟨j,_,_⟩ := inf []
    obtain ⟨s,t | ⟨I,p⟩⟩ := required e j q
    · exact ⟨s,.inl t⟩
    · exact ⟨s,.inr ⟨I,fun D d => (p.sets D d).2,p⟩⟩
  · rintro ⟨s,t | ⟨I,_,p⟩⟩
    · exact all_possible inf s t
    · exact profile_sufficient m inf s p

end

#print axioms empty_indexed
#print axioms required
#print axioms profile_sufficient
#print axioms free_exists
#print axioms common_full

end Empty
end AbelianSpectra
