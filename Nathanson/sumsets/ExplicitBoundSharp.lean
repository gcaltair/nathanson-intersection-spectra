import ExplicitBound
import ExactRows
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Sharpness of the positive-modulus recovery estimate

For each e ≥ 2, m ≥ 1 and k ≥ 1, use one cyclic factor of order e*m and
infinitely many cyclic factors of order e.  The core consists of zero
and k coordinate generators.  A point at distance
L = k*(e-1) + e*(m-1) forces the uniform recovery estimate to be sharp:
if L ≥ 3, exactly the order L-1 can fail, for both kinds of families.
-/

set_option autoImplicit false
namespace AbelianSpectra.Explicit.Sharp
open Indexed ProductIntersections
universe v

abbrev Space (e m : Nat) := ZMod (e*m) × (Nat → ZMod e)

def gen (e m : Nat) : Space e m := (1,0)
def axis (e m i : Nat) : Space e m := (0,fun j => if j=i then 1 else 0)

section
variable {e m i j n : Nat}

theorem gen_first (i e m : Nat) : (i • gen e m).1 = (i : ZMod (e*m)) :=
  Nat.smul_one_eq_cast i

theorem gen_period (e m : Nat) : (e*m) • gen e m = 0 := by
  apply Prod.ext
  · exact (gen_first _ _ _).trans (ZMod.natCast_self _)
  · exact nsmul_zero _

theorem axis_at (i e m n : Nat) : (n • axis e m i).2 i = (n : ZMod e) := by
  change n • (if i=i then (1:ZMod e) else 0) = _
  rw [ite_eq_left rfl,Nat.smul_one_eq_cast]

theorem axis_away (p : i ≠ j) (e m n : Nat) : (n • axis e m i).2 j = 0 := by
  change n • (if j=i then (1:ZMod e) else 0) = _
  rw [ite_eq_right (Ne.symm p),nsmul_zero]

theorem axis_inj (p : ¬ e ∣ n) (m : Nat) :
    Function.Injective (fun i => n • axis e m i) := by
  intro i j eq
  by_contra ne
  have a := congrArg (fun t : Space e m => t.2 i) eq
  change (n • axis e m i).2 i = (n • axis e m j).2 i at a
  rw [axis_at,axis_away (Ne.symm ne)] at a
  exact p ((ZMod.natCast_eq_zero_iff _ _).mp a)

theorem large (he : 2 ≤ e) (m : Nat) : Infinite (Space e m) := by
  have p : ¬ e ∣ 1 := fun h => by have := Nat.le_of_dvd (by omega : 0 < 1) h; omega
  exact Infinite.of_injective _ (axis_inj p m)

theorem image_mem (e m i : Nat) : (e*i) • gen e m ∈ multiples (Space e m) e :=
  ⟨i • gen e m,by change e • i • gen e m = _; rw [← mul_nsmul,Nat.mul_comm i e]⟩

theorem image_gen (he : 2 ≤ e) (hm : 0 < m) {x : Space e m}
    (p : x ∈ multiples (Space e m) e) :
    ∃ i < m, (e*i) • gen e m = x := by
  have : NeZero (e*m) := ⟨Nat.ne_of_gt (Nat.mul_pos (by omega) hm)⟩
  obtain ⟨y,rfl⟩ := p
  let b := y.1.val
  have eq : (e*b) • gen e m = e • y := by
    apply Prod.ext
    · rw [gen_first,Nat.cast_mul,Prod.smul_fst,nsmul_eq_mul]
      exact congrArg ((e : ZMod (e*m)) * ·) (ZMod.natCast_zmod_val _)
    · funext i
      change (e*b) • (0 : ZMod e) = e • y.2 i
      rw [nsmul_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  refine ⟨b%m,Nat.mod_lt _ hm,?_⟩
  calc
    _ = (e*(b%m) + e*m*(b/m)) • gen e m := by
      rw [add_nsmul,mul_nsmul (gen e m) (e*m) (b/m),gen_period,nsmul_zero,add_zero]
    _ = e • y := by rw [Nat.mul_assoc e m,← Nat.mul_add,Nat.mod_add_div,eq]

theorem modulus (he : 2 ≤ e) (hm : 0 < m) : Modulus (Space e m) e := by
  constructor
  · apply (Set.finite_lt_nat m |>.image (fun i => (e*i) • gen e m)).subset
    intro x p
    exact image_gen he hm p
  · intro n f
    by_contra p
    apply Set.infinite_range_of_injective (axis_inj p m)
    exact f.subset (fun _ ⟨i,h⟩ => ⟨axis e m i,h⟩)

theorem image_size (he : 2 ≤ e) (hm : 0 < m) :
    (modulus he hm).finite.toFinset.card = m := by
  symm
  refine (Finset.card_range m).symm.trans ?_
  apply Finset.card_bij (fun i _ => (e*i) • gen e m)
  · exact fun i _ => (modulus he hm).finite.mem_toFinset.mpr (image_mem _ _ _)
  · intro i ip j jp eq
    have g := congrArg (fun t : Space e m => t.1.val) eq
    change ((e*i) • gen e m).1.val = ((e*j) • gen e m).1.val at g
    have ep : 0 < e := by omega
    rw [gen_first,gen_first,
      ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp ip) ep),
      ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp jp) ep)] at g
    exact Nat.mul_left_cancel ep g
  · intro x p
    obtain ⟨i,h,t⟩ := image_gen he hm ((modulus he hm).finite.mem_toFinset.mp p)
    exact ⟨i,Finset.mem_range.mpr h,t⟩
end

def core (e m : Nat) : Nat → Set (Space e m)
  | 0 => {gen e m,0}
  | t+1 => insert (axis e m t) (core e m t)

def top (e m : Nat) : Nat → Space e m
  | 0 => (e*m-1) • gen e m
  | t+1 => top e m t + (e-1) • axis e m t

/-- The core has t+2 points. -/
def level (e m t : Nat) := (t+1)*(e-1) + e*(m-1)

section
variable {e m t i j h : Nat} {x : Space e m}

theorem level_zero (he : 2 ≤ e) (hm : 0 < m) : level e m 0 = e*m-1 := by
  have a := Nat.mul_le_mul_left e hm
  rw [Nat.mul_one] at a
  rw [level,Nat.zero_add,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
  omega

theorem level_succ (e m t : Nat) : level e m (t+1) = level e m t + (e-1) := by
  rw [level,level,Nat.succ_mul (t+1)]
  omega

theorem base_letters (e m t : Nat) : 0 ∈ core e m t ∧ gen e m ∈ core e m t := by
  induction t with
  | zero => exact ⟨.inr rfl,.inl rfl⟩
  | succ t ih => exact ⟨.inr ih.1,.inr ih.2⟩

theorem core_zero (p : x ∈ core e m t) (hi : t ≤ i) : x.2 i = 0 := by
  induction t generalizing x with
  | zero =>
    rcases p with rfl|q
    · rfl
    · change x=0 at q
      rw [q]
      rfl
  | succ t ih =>
    rcases p with rfl|q
    · change (if i=t then (1:ZMod e) else 0) = _
      exact ite_eq_right (by omega)
    · exact ih q (by omega)

theorem sum_zero_at (p : x ∈ Sums (core e m t) h) (hi : t ≤ i) : x.2 i = 0 := by
  induction h generalizing x with
  | zero => rw [sum_zero.mp p]; rfl
  | succ h ih =>
    obtain ⟨a,s,b,r,rfl⟩ := sum_succ.mp p
    change a.2 i + b.2 i = _
    rw [core_zero s hi,ih r,add_zero]

theorem one_nonzero {d : Nat} (hd : 2 ≤ d) : (1:ZMod d) ≠ 0 := by
  intro eq
  have h : d ∣ 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by rwa [Nat.cast_one])
  have := Nat.le_of_dvd (by omega : 0 < 1) h
  omega

theorem core_size (he : 2 ≤ e) (hm : 0 < m) (t : Nat) :
    ∃ f : (core e m t).Finite, f.toFinset.card = t+2 := by
  induction t with
  | zero =>
    have a := Nat.mul_le_mul_left e hm
    rw [Nat.mul_one] at a
    have u : gen e m ∉ ({0} : Set (Space e m)) := by
      intro eq
      exact one_nonzero (d:=e*m) (by omega) (congrArg Prod.fst (show gen e m=0 from eq))
    let f := Set.finite_singleton (0 : Space e m)
    rw [core]
    refine ⟨f.insert (gen e m),?_⟩
    rw [card_insert f u]
    have q : f.toFinset = {0} := by ext; simp
    rw [q,Finset.card_singleton]
  | succ t ih =>
    obtain ⟨f,q⟩ := ih
    have u : axis e m t ∉ core e m t := by
      intro p
      have a := core_zero p (Nat.le_refl t)
      change (if t=t then (1:ZMod e) else 0) = 0 at a
      rw [ite_eq_left rfl] at a
      exact one_nonzero he a
    rw [core]
    refine ⟨f.insert _,?_⟩
    rw [card_insert f u,q]

theorem top_mem (he : 2 ≤ e) (hm : 0 < m) (t : Nat) :
    top e m t ∈ Sums (core e m t) (level e m t) := by
  induction t with
  | zero =>
    rw [level_zero he hm,top]
    exact sum_repeat _ (base_letters _ _ _).2
  | succ t ih =>
    rw [level_succ,top]
    exact sum_add (sum_mono ih (fun _ v => .inr v)) (sum_repeat _ (.inl rfl))

theorem last_le {d : Nat} (hd : 0 < d)
    (q : (i : ZMod d) = ((d-1 : Nat) : ZMod d)) : d-1 ≤ i := by
  have v := congrArg ZMod.val q
  rw [ZMod.val_natCast,ZMod.val_natCast_of_lt (by omega)] at v
  exact v ▸ Nat.mod_le i d

theorem axis_agree (m j : Nat) (q : (i : ZMod e) = ((e-1 : Nat) : ZMod e)) :
    i • axis e m j = (e-1) • axis e m j := by
  apply Prod.ext
  · change i • (0:ZMod (e*m)) = (e-1) • (0:ZMod (e*m))
    rw [nsmul_zero,nsmul_zero]
  · funext a
    by_cases eq : j=a
    · subst a
      rw [axis_at,axis_at,q]
    · rw [axis_away eq,axis_away eq]

/-- Every expression for the top point uses at least the weighted bound. -/
theorem top_distance (he : 2 ≤ e) (hm : 0 < m)
    (p : top e m t ∈ Sums (core e m t) h) : level e m t ≤ h := by
  induction t generalizing h with
  | zero =>
    have v : core e m 0 ⊆ {gen e m} ∪ ({0} : Set (Space e m)) := fun _ w => w
    obtain ⟨i,j,a,b,l,eq,s,q⟩ := sum_split (sum_mono p v)
    rw [sum_singleton s,sum_singleton q,nsmul_zero,add_zero,top] at eq
    have u := congrArg Prod.fst eq
    rw [gen_first,gen_first] at u
    have g := last_le (Nat.mul_pos (by omega : 0 < e) hm) u
    rw [level_zero he hm]
    omega
  | succ t ih =>
    have v : core e m (t+1) ⊆ core e m t ∪ ({axis e m t} : Set (Space e m)) :=
      fun _ w => Or.symm w
    obtain ⟨i,j,a,b,l,eq,s,q⟩ := sum_split (sum_mono p v)
    rw [sum_singleton q,top] at eq
    have u := congrArg (fun y : Space e m => y.2 t) eq
    change a.2 t + (j • axis e m t).2 t =
      (top e m t).2 t + ((e-1) • axis e m t).2 t at u
    rw [sum_zero_at s (Nat.le_refl t),sum_zero_at (top_mem he hm t) (Nat.le_refl t),
        zero_add,zero_add,axis_at,axis_at] at u
    have g := last_le (by omega : 0 < e) u
    rw [axis_agree m t u] at eq
    have ae := add_right_cancel eq
    rw [ae] at s
    have := ih s
    rw [level_succ]
    omega

end

section
variable {e m t d : Nat}

theorem axis_period (e m t : Nat) : e • axis e m t = 0 := by
  apply Prod.ext
  · exact nsmul_zero _
  · funext i
    change e • (axis e m t).2 i = 0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem top_image (he : 2 ≤ e) (hm : 0 < m) (t : Nat) :
    e • top e m t = (m-1) • (e • gen e m) := by
  induction t with
  | zero =>
    have a := Nat.mul_le_mul_left e hm
    rw [Nat.mul_one] at a
    apply add_right_cancel (b:=e • gen e m)
    rw [top,← nsmul_add,← succ_nsmul,show e*m-1+1=e*m by omega,
      gen_period,nsmul_zero,← succ_nsmul,show m-1+1=m by omega,← mul_nsmul,gen_period]
  | succ t ih =>
    have u : e • ((e-1) • axis e m t) = 0 := by
      rw [← mul_nsmul,Nat.mul_comm (e-1) e,mul_nsmul,axis_period,nsmul_zero]
    rw [top,nsmul_add,ih,u,add_zero]

theorem top_cost (he : 2 ≤ e) (hm : 0 < m) (hd : d+1 = level e m t) :
    e • top e m t ∈ Sums (Sums (core e m t) e ∩ multiples (Space e m) e) d := by
  have le : m-1 ≤ d := by
    have a := Nat.le_mul_of_pos_left (m-1) (by omega : 0<e)
    have b := Nat.le_mul_of_pos_left (e-1) (Nat.succ_pos t)
    change e-1 ≤ (t+1)*(e-1) at b
    unfold level at hd
    omega
  have z : (0 : Space e m) ∈ Sums (core e m t) e ∩ multiples (Space e m) e :=
    ⟨pad_zero (base_letters _ _ _).1 (sums_zero _) (Nat.zero_le _),⟨0,nsmul_zero e⟩⟩
  rw [top_image he hm t]
  exact pad_zero z (sum_repeat _ ⟨sum_repeat _ (base_letters _ _ _).2,⟨_,rfl⟩⟩) le

end

section
variable {e m t d : Nat}

theorem all_at_level (he : 2 ≤ e) (hm : 0 < m) (t : Nat) :
    Span (core e m t) ⊆ Sums (core e m t) (level e m t) := by
  obtain ⟨f,s⟩ := core_size he hm t
  have r := saturation (modulus he hm) (by omega) f (base_letters _ _ _).1
  rw [s,image_size he hm,show t+2-1=t+1 by omega] at r
  intro y p
  exact r ∅ (Set.empty_subset _) _ Set.Subset.rfl (Set.empty_subset _)
    (span_mono Set.subset_union_left p)

theorem isolated (he : 2 ≤ e) (hm : 0 < m) (hd : d+1 = level e m t) (big : 2 ≤ d) :
    Isolated {0} d d (core e m t) (top e m t) := by
  have q : top e m t ∈ Span (core e m t) := ⟨_,top_mem he hm t⟩
  have r := all_at_level he hm t
  rw [← hd] at r
  refine ⟨(core_size he hm t).choose,(base_letters _ _ _).1,fun _ _ _ z _ => z,?_,?_,?_⟩
  · intro y p
    change y=0 at p
    rw [p,sub_zero]
    exact fun v => by have := top_distance he hm v; omega
  · exact fun _ p => r (span_add q (letter p))
  · exact pad_zero (base_letters _ _ _).1 (r (span_add q q)) (by omega)

theorem ready (he : 2 ≤ e) (hm : 0 < m) (hd : d+1 = level e m t) (big : 2 ≤ d) :
    Exact.Ready (Extra (core e m t) d (top e m t)) e := by
  have tab := (isolated he hm hd big).table big
  refine ⟨⟨tab.finite,tab.base,tab.plus⟩,⟨0,tab.neutral e,0,nsmul_zero e⟩,?_⟩
  intro h x u
  rcases u with u | ⟨rfl,rfl⟩
  · exact scalar_sum (fun a p => .inl (sum_repeat e p)) u
  · exact sum_mono (top_cost he hm hd) (fun _ v => ⟨.inl v.1,v.2⟩)

def except (d h : Nat) := 0 < h ∧ h ≠ d

theorem exact_top (he : 2 ≤ e) (hm : 0 < m) (hd : d+1 = level e m t) (big : 2 ≤ d) :
    ∃ A, Chain (core e m t) (except d) A ∧
      Persistent A = Extra (core e m t) d (top e m t) := by
  have : Infinite (Space e m) := large he m
  obtain ⟨A,s,p⟩ := (ready he hm hd big).realize (modulus he hm)
  refine ⟨A,⟨s,?_,?_⟩,p⟩
  · have l : Persistent A 1 = core e m t := by rw [p,extra_one _ _ big]
    intro z
    rw [← l]
    exact ⟨fun a n => sum_one.mp (a n),fun a n => sum_one.mpr (a n)⟩
  · intro h hp
    change except d h ↔ ∀ z, z ∈ Persistent A h ↔ z ∈ Sums (core e m t) h
    rw [p]
    constructor
    · exact fun g _ => ⟨fun u => u.resolve_right (fun q => g.2 q.1),fun u => .inl u⟩
    · intro g
      refine ⟨hp,?_⟩
      intro eq
      subst h
      have v := (g (top e m t)).mp (.inr ⟨rfl,rfl⟩)
      have := top_distance he hm v
      omega

/-- For every triple of sizes e,m,k in the stated range there is a
prescribed core of size k+1 attaining the last possible recovery.
The same core works for all infinite index types. -/
theorem sharp {k : Nat} (he : 2 ≤ e) (hm : 0 < m) (hk : 1 ≤ k)
    (hl : 3 ≤ k*(e-1)+e*(m-1)) :
    let L := k*(e-1)+e*(m-1)
    Infinite (Space e m) ∧ ∃ (r : Modulus (Space e m) e) (C : Set (Space e m)) (f : C.Finite),
      r.finite.toFinset.card = m ∧ f.toFinset.card = k+1 ∧ 0 ∈ C ∧
      InFamily (additive (Space e m)) (fun z => z ∈ C) (except (L-1)) ∧
      ∀ Q : Type v, General.InfiniteType Q →
        General.InFamily Q (additive (Space e m)) (fun z => z ∈ C) (except (L-1)) := by
  intro L
  have hd : L-1+1 = level e m (k-1) := by
    rw [level,show k-1+1=k by omega]
    unfold L
    omega
  obtain ⟨f,s⟩ := core_size he hm (k-1)
  obtain ⟨A,u,_⟩ := exact_top he hm hd (by unfold L; omega)
  have p := u.original (fun q => Nat.lt_irrefl 0 q.1)
  exact ⟨large he m,modulus he hm,core e m (k-1),f,image_size he hm,by omega,
    (base_letters _ _ _).1,p,fun _ inf => Compression.indexed_of_chain f inf p⟩

end

#print axioms modulus
#print axioms image_size
#print axioms core_size
#print axioms top_distance
#print axioms top_cost
#print axioms exact_top
#print axioms sharp

end AbelianSpectra.Explicit.Sharp
