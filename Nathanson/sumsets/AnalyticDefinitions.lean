import PrefixData

/-!
A self-contained fragment of classical descriptive set theory on Baire
space. "Closed" uses the product of the discrete topologies, by saying that
each point of the complement has a basic open neighborhood in it.
-/
set_option autoImplicit false
namespace ProductIntersections.Encoding

def ClosedPair (R : Baire → Baire → Prop) : Prop :=
  ∀ x y, ¬ R x y → ∃ n, ∀ x' y', Agree n x x' → Agree n y y' → ¬ R x' y'

def Analytic (P : Family Baire) : Prop :=
  ∃ R : Baire → Baire → Prop, ClosedPair R ∧ ∀ x, P x ↔ ∃ y, R x y

def Depends (n : Nat) (P : Family Baire) : Prop :=
  ∀ x y, Agree n x y → (P x ↔ P y)

inductive Borel : Family Baire → Prop
| basic {P : Family Baire} (n : Nat) (h : Depends n P) : Borel P
| compl {P : Family Baire} (b : Borel P) : Borel (fun x => ¬ P x)
| union {P : Nat → Family Baire} (b : ∀ n, Borel (P n)) : Borel (fun x => ∃ n, P n x)

variable {P A : Family Baire} {n m : Nat} {x y : Baire}

theorem Agree.short (a : Agree n x y) (h : m ≤ n) : Agree m x y :=
  fun i e => a i (Nat.lt_of_lt_of_le e h)

theorem analytic_iff_prefix :
    Analytic P ↔ ∃ T : List Nat → List Nat → Prop,
      ∀ x, P x ↔ ∃ y, ∀ n, T (cut x n) (cut y n) := by
  constructor
  · rintro ⟨R,close,spec⟩
    refine ⟨fun u v => ∃ x y, cut x u.length = u ∧ cut y v.length = v ∧ R x y,fun x => ?_⟩
    rw [spec x]
    constructor
    · rintro ⟨y,h⟩
      exact ⟨y,fun n => ⟨x,y,by simp,by simp,h⟩⟩
    rintro ⟨y,h⟩
    refine ⟨y,Classical.byContradiction fun e => ?_⟩
    obtain ⟨n,b⟩ := close x y e
    obtain ⟨p,q,f,g,r⟩ := h n
    simp only [length_cut] at f g
    exact b p q (agree_of_cut f.symm) (agree_of_cut g.symm) r
  · rintro ⟨T,spec⟩
    refine ⟨fun x y => ∀ n, T (cut x n) (cut y n),?_,spec⟩
    intro x y e
    obtain ⟨n,h⟩ := Classical.not_forall.mp e
    refine ⟨n,fun p q f g r => h ?_⟩
    rw [cut_congr f,cut_congr g]
    exact r n

theorem Analytic.congr (a : Analytic A) (e : ∀ x, A x ↔ P x) : Analytic P := by
  rwa [show P = A from funext fun x => propext (e x).symm]

theorem Borel.congr (a : Borel A) (e : ∀ x, A x ↔ P x) : Borel P := by
  rwa [show P = A from funext fun x => propext (e x).symm]

theorem Analytic.basic (n : Nat) (d : Depends n P) : Analytic P :=
  ⟨fun x _ => P x,fun x _ t => ⟨n,fun u _ a _ f => t ((d x u a).mpr f)⟩,
    fun _ => ⟨fun p => ⟨fun _ => 0,p⟩,fun h => h.choose_spec⟩⟩

theorem Analytic.union {A : Nat → Family Baire} (b : ∀ n, Analytic (A n)) :
    Analytic (fun x => ∃ n, A n x) := by
  let R := fun n => (b n).choose
  let tl : Baire → Baire := fun y i => y (i+1)
  refine ⟨fun x y => R (y 0) x (tl y),?_,?_⟩
  · intro x y t
    obtain ⟨n,h⟩ := (b (y 0)).choose_spec.1 x (tl y) t
    refine ⟨n+1,fun u v a c r => ?_⟩
    change R (v 0) u (tl v) at r
    rw [← c 0 (by omega)] at r
    exact h u (tl v) (a.short (by omega)) (fun i l => c (i+1) (by omega)) r
  · intro x
    constructor
    · rintro ⟨n,e⟩
      obtain ⟨z,f⟩ := ((b n).choose_spec.2 x).mp e
      let y : Baire := fun i => if i=0 then n else z (i-1)
      have k : tl y = z := by funext i; simp [tl,y]
      exact ⟨y,by change R n x (tl y); rw [k]; exact f⟩
    · rintro ⟨y,f⟩
      exact ⟨y 0,((b (y 0)).choose_spec.2 x).mpr ⟨tl y,f⟩⟩

def sectionAt (y : Baire) (n : Nat) : Baire := fun i => y (code n i)

theorem section_glue (f : Nat → Baire) : ∃ y, ∀ n, sectionAt y n = f n := by
  classical
  let y : Baire := fun j => if h : ∃ a b, code a b = j then
    f h.choose h.choose_spec.choose else 0
  refine ⟨y,fun n => funext fun i => ?_⟩
  have e : ∃ a b, code a b = code n i := ⟨n,i,rfl⟩
  unfold sectionAt y
  rw [dite_eq_left e]
  obtain ⟨a,b⟩ := code_inj e.choose_spec.choose_spec
  rw [b,a]

def bound (n : Nat) : Nat → Nat
| 0 => 0
| k+1 => bound n k + code n k + 1

theorem code_bound {i k : Nat} (n : Nat) (e : i < k) : code n i < bound n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [bound]
    by_cases h : i = k
    · subst i; omega
    · have := ih (by omega); omega

theorem Analytic.inter {A : Nat → Family Baire} (b : ∀ n, Analytic (A n)) :
    Analytic (fun x => ∀ n, A n x) := by
  let R := fun n => (b n).choose
  refine ⟨fun x y => ∀ n, R n x (sectionAt y n),?_,?_⟩
  · intro x y t
    obtain ⟨n,v⟩ := Classical.not_forall.mp t
    obtain ⟨k,h⟩ := (b n).choose_spec.1 x (sectionAt y n) v
    refine ⟨k+bound n k,fun u w a c r => ?_⟩
    exact h u (sectionAt w n) (a.short (by omega))
      (fun i l => c (code n i) (by have := code_bound n l; omega)) (r n)
  · intro x
    constructor
    · intro f
      have e (n : Nat) := ((b n).choose_spec.2 x).mp (f n)
      obtain ⟨y,eq⟩ := section_glue (fun n => (e n).choose)
      exact ⟨y,fun n => by rw [eq]; exact (e n).choose_spec⟩
    · rintro ⟨y,f⟩ n
      exact ((b n).choose_spec.2 x).mpr ⟨sectionAt y n,f n⟩

theorem Borel.both (b : Borel P) : Analytic P ∧ Analytic (fun x => ¬ P x) := by
  induction b with
  | basic n d => exact ⟨.basic n d,.basic n fun x y u => not_congr (d x y u)⟩
  | compl _ ih => exact ⟨ih.2,ih.1.congr fun _ => ⟨fun p h => h p,Classical.byContradiction⟩⟩
  | union _ ih =>
    refine ⟨.union fun n => (ih n).1,?_⟩
    exact (Analytic.inter fun n => (ih n).2).congr fun _ => not_exists.symm

#print axioms analytic_iff_prefix
#print axioms Borel.both
end ProductIntersections.Encoding
