import FiniteObstructions

/-!
An arbitrary set system can be encoded with products of length at most
three. All products of length four are zero. Copies indexed by ℕ allow
one to use a set repeatedly without repeating a family member.
-/
set_option autoImplicit false
namespace ProductIntersections.Covers
universe u v w
variable {I : Type u} {J : Type v}

abbrev Key (J : Type v) := J × Nat

inductive E (I : Type u) (J : Type v)
| zero
| atom (j : Key J)
| mark (i : I)
| square (j : Key J)
| pair (i : I)
| cube
open E

variable (D : J → I → Prop)

open Classical in
noncomputable def mul : Law (E I J)
  | atom i, atom j => if i=j then square i else zero
  | atom j, mark i | mark i, atom j => if D j.1 i then zero else pair i
  | square i, atom j | atom j, square i => if i=j then cube else zero
  | _, _ => zero

theorem comm (a b : E I J) : mul D a b = mul D b a := by
  cases a <;> cases b <;> try rfl
  rename_i i j
  by_cases e : i=j
  · subst j; rfl
  simp [mul,e,Ne.symm e]

theorem zero_mul (z : E I J) : mul D zero z = zero := by cases z <;> rfl
theorem pair_mul (i : I) (z : E I J) : mul D (pair i) z = zero := by cases z <;> rfl
theorem cube_mul (z : E I J) : mul D cube z = zero := by cases z <;> rfl

theorem triple (a b c : E I J) (u : mul D (mul D a b) c ≠ zero) :
    ∃ j, a=atom j ∧ b=atom j ∧ c=atom j ∧ mul D (mul D a b) c=cube := by
  cases a <;> cases b <;> simp [mul] at u
  case atom.atom i j =>
    by_cases e : i=j
    · subst j
      cases c <;> simp at u
      rename_i k
      subst k
      exact ⟨i,rfl,rfl,rfl,by simp [mul]⟩
    · simp [e] at u
  case atom.mark i j =>
    by_cases e : D i.1 j <;> simp [e] at u
  case mark.atom j i =>
    by_cases e : D i.1 j <;> simp [e] at u
  all_goals
    rename_i i j
    by_cases e : i=j
    · subst j; simp at u
    · have v := Ne.symm e; simp [e,v] at u

theorem triple_swap (a b c : E I J) (u : mul D (mul D a b) c ≠ zero) :
    mul D (mul D a b) c = mul D (mul D c b) a := by
  obtain ⟨_,rfl,rfl,rfl,_⟩ := triple D a b c u
  rfl

theorem assoc (a b c : E I J) : mul D (mul D a b) c = mul D a (mul D b c) := by
  rw [comm D a (mul D b c),comm D b c]
  by_cases u : mul D (mul D a b) c = zero
  · by_cases v : mul D (mul D c b) a = zero
    · exact u.trans v.symm
    · exact (triple_swap D c b a v).symm
  · exact triple_swap D a b c u

noncomputable def law : SemigroupOn (E I J) := ⟨mul D,assoc D⟩

def core : Family (E I J) := fun z => z=zero ∨ ∃ i, z=mark i

def stage (P : Family (Key J)) : Family (E I J) :=
  fun z => core z ∨ ∃ j, P j ∧ z=atom j

theorem core_mul {a b : E I J} (p : core a) (r : core b) : mul D a b = zero := by
  rcases p with rfl | ⟨_,rfl⟩ <;> rcases r with rfl | ⟨_,rfl⟩ <;> rfl

theorem zero_fold (L : List (E I J)) : L.foldl (mul D) zero = zero := by
  induction L with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons,zero_mul]; exact ih

variable {D} {P : Family (E I J)} {x : E I J} {h : Nat}

theorem core_word (p : 0 < h) : Word (mul D) core h zero := by
  induction h with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact Word.one.mpr (.inl rfl)
    | succ n => exact (ih (by omega)).snoc (.inl rfl)

theorem core_trivial (u : 2 ≤ h) (w : Word (mul D) core h x) : x = zero := by
  obtain ⟨_,l,⟨a,L,rfl,rfl⟩,m⟩ := w
  cases L with
  | nil => simp at l; omega
  | cons b R =>
    have t := core_mul D (m a (by simp)) (m b (by simp))
    rw [List.foldl_cons,t,zero_fold]

theorem long_trivial (u : 4 ≤ h) (w : Word (mul D) P h x) : x = zero := by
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
        have t : mul D (mul D (mul D a b) c) d = zero := by
          by_cases z : mul D (mul D a b) c = zero
          · rw [z,zero_mul]
          · obtain ⟨_,_,_,_,e⟩ := triple D _ _ _ z
            rw [e,cube_mul]
        rw [List.foldl_cons,List.foldl_cons,List.foldl_cons,t,zero_fold]

theorem needs_atom (w : Word (mul D) P 3 x) (u : x ≠ zero) :
    ∃ j, P (atom j) ∧ x=cube := by
  obtain ⟨_,l,⟨a,L,rfl,rfl⟩,m⟩ := w
  cases L with
  | nil => simp at l
  | cons b R =>
    cases R with
    | nil => simp at l
    | cons c T =>
      have : T = [] := by simpa using l
      subst T
      obtain ⟨j,rfl,_,_,e⟩ := triple D a b c u
      exact ⟨j,m _ (by simp),e⟩

theorem cube_word {j : Key J} (p : P (atom j)) : Word (mul D) P 3 cube := by
  refine ⟨[atom j,atom j,atom j],rfl,⟨_,_,rfl,?_⟩,?_⟩
  · simp [mul]
  · intro a v
    have : a = atom j := by simpa using v
    rwa [this]

theorem forced {i : I} (inc : ∀ z, core z → P z)
    (b : ¬ Word (mul D) P 2 (pair i)) {j : Key J} (p : P (atom j)) : D j.1 i := by
  apply Classical.byContradiction
  intro d
  apply b
  have g : P (mark i) := inc _ (.inr ⟨i,rfl⟩)
  have t : Word (mul D) P 2 (mul D (atom j) (mark i)) :=
    (Word.one (op:=mul D) |>.mpr p).snoc g
  simpa [mul,d] using t

#print axioms assoc
#print axioms comm
#print axioms long_trivial
end ProductIntersections.Covers
