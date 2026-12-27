import OriginalFormulation
import Mathlib.Data.Set.Countable

/-!
# Realizing simultaneous tests of vertices and pairs

Order n+2 has countably many possible output labels j. At order 2
one ordered pair of vertices must have at most one output. At higher
orders the control symbol between the two vertices encodes the label.
A separate shorter word over the core makes each higher output available
at every order below its own. A proper factor of a terminal word has
at most one vertex, which then occurs at an endpoint.
-/
set_option autoImplicit false
namespace Nathanson.Detector

structure Rules (V J : Type) where
  single : Nat → J → V → Prop
  pair : Nat → J → V → V → Prop
  unique : ∀ j k v w, pair 0 j v w → pair 0 k v w → j=k

inductive Token (V J : Type)
| atom (v : V)
| ask (n : Nat) (j : J)
| gate (n : Nat) (j : J)
| back (n : Nat) (j : J)
| pad (i : Nat)

variable {V J : Type} {r : Rules V J}
open Token

/-- Each padding letter occurs at most once in a terminal word. -/
def filler (n : Nat) : List (Token V J) := (List.range n).map pad

@[simp] theorem filler_length (n : Nat) : (filler (V:=V) (J:=J) n).length = n := by
  simp [filler]

theorem filler_succ (n : Nat) :
    filler (V:=V) (J:=J) (n+1) = filler n ++ [pad n] := by
  simp [filler,List.range_succ]

@[simp] theorem filler_zero : filler (V:=V) (J:=J) 0 = [] := rfl

@[simp] theorem filler_atom (n : Nat) (v : V) : atom v ∉ filler (J:=J) n := by
  simp [filler]

inductive Term (r : Rules V J) : List (Token V J) → Nat × J → Prop
| single {n : Nat} {j : J} {v : V} (s : r.single n j v) :
    Term r (atom v :: ask n j :: filler n) (n,j)
| two {j : J} {v w : V} (p : r.pair 0 j v w) :
    Term r [atom v, atom w] (0,j)
| more {n : Nat} {j : J} {v w : V} (p : r.pair (n+1) j v w) :
    Term r (atom v :: gate n j :: (filler n ++ [atom w])) (n+1,j)
| backup (n : Nat) (j : J) :
    Term r (back n j :: filler (n+1)) (n+1,j)

def Terminal (r : Rules V J) (W : List (Token V J)) := ∃ k, Term r W k
def Valid (r : Rules V J) (W : List (Token V J)) :=
  ∃ P Q : List (Token V J), Terminal r (P++W++Q)

def Start : Token V J → Prop
| .atom _ | .back .. => True
| _ => False

def Quiet (L : List (Token V J)) := ∀ v, atom v ∉ L

def expected : List (Token V J) → Nat
| atom _ :: ask n _ :: _ => n+2
| atom _ :: gate n _ :: _ => n+3
| back n _ :: _ => n+2
| _ => 2

variable {L P Q T : List (Token V J)} {k j : Nat × J}

theorem Term.unique (p : Term r L k) (q : Term r L j) : k=j := by
  cases p with
  | single => cases q; rfl
  | two a =>
    cases q with
    | two b => exact congrArg (Prod.mk 0) (r.unique _ _ _ _ a b)
  | @more n i v w =>
    generalize filler n ++ [atom w] = U at q
    cases q
    rfl
  | backup => cases q; rfl

theorem Term.size (p : Term r L k) : L.length ≤ k.1+2 := by
  cases p <;> simp

theorem Term.expected_length (p : Term r L k) (Q : List (Token V J)) :
    expected (L++Q) = L.length := by
  cases p <;> simp [expected]

theorem Term.no_extension (p : Term r L k) (q : Terminal r (L++Q)) : Q=[] := by
  have h := q.choose_spec.expected_length []
  rw [List.append_nil,p.expected_length,List.length_append] at h
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem Term.begins (p : Term r L k) :
    ∃ a W, Start a ∧ W≠[] ∧ L=a::W := by
  cases p <;> refine ⟨_,_,?_,?_,rfl⟩ <;> simp [Start,filler_succ]

theorem Term.middle (p : Term r L k) (a : Token V J)
    (t : a ∈ L.tail.dropLast) : ¬Start a := by
  cases p with
  | @single n =>
    cases n with
    | zero => simp at t
    | succ n =>
      rw [List.tail_cons,filler_succ,← List.cons_append,List.dropLast_concat] at t
      rcases List.mem_cons.mp t with rfl|l
      · exact id
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
      exact id
  | two => simp at t
  | more =>
    rw [List.tail_cons,←List.cons_append,List.dropLast_concat] at t
    rcases List.mem_cons.mp t with rfl|l
    · exact id
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
    exact id
  | backup =>
    rw [List.tail_cons,filler_succ,List.dropLast_concat] at t
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp t
    exact id

theorem Term.inner (p : Term r (P++L++Q) k) (a : P≠[]) (b : Q≠[])
    (v : Token V J) (t : v∈L) : ¬Start v := by
  apply p.middle
  rw [List.append_assoc,List.tail_append_of_ne_nil a,←List.append_assoc,
    List.dropLast_append_of_ne_nil b]
  exact List.mem_append_left _ (List.mem_append_right _ t)

theorem Term.no_interior (p : Term r L k) (q : Terminal r (P++L++Q)) :
    P=[] ∧ Q=[] := by
  by_cases e : P=[]
  · subst P
    exact ⟨rfl,p.no_extension (by simpa only [List.nil_append] using q)⟩
  obtain ⟨a,W,h,t,rfl⟩ := p.begins
  have s : Terminal r (P++[a]++(W++Q)) := by simpa only [List.append_assoc,
    List.cons_append,List.nil_append] using q
  exact False.elim (s.choose_spec.inner e (by simp [t]) a (by simp) h)

theorem Term.valid (p : Term r L k) : Valid r L := by
  exact ⟨[],[],by simpa only [List.nil_append,List.append_nil] using
    (show Terminal r L from ⟨_,p⟩)⟩

theorem Valid.prefix (p : Valid r (L++T)) : Valid r L := by
  obtain ⟨A,B,v⟩ := p
  exact ⟨A,T++B,by simpa only [List.append_assoc] using v⟩

theorem Valid.suffix (p : Valid r (L++T)) : Valid r T := by
  obtain ⟨A,B,v⟩ := p
  exact ⟨A++L,B,by simpa only [List.append_assoc] using v⟩

theorem Terminal.left (p : Terminal r L) (b : T ≠ []) : ¬Valid r (T++L) := by
  rintro ⟨A,B,u⟩
  rw [←List.append_assoc A T L] at u
  exact b (List.append_eq_nil_iff.mp (p.choose_spec.no_interior u).1).2

theorem Terminal.right (p : Terminal r L) (b : T ≠ []) : ¬Valid r (L++T) := by
  rintro ⟨A,B,u⟩
  have z : Terminal r (A++L++(T++B)) := by simpa only [List.append_assoc] using u
  exact b (List.append_eq_nil_iff.mp (p.choose_spec.no_interior z).2).1

end Nathanson.Detector
