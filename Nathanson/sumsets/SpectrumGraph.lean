import IndexedSpectra

/-!
# A commutative semigroup encoding graphs

All powers and lengths are literal, as in SemigroupSpectra. Each vertex
has one ray of each height ≥3 and of each copy number. The last element
of all rays of height h is shared, and further products fall into a sink.
All products between distinct compatible atoms go to the ordinary
two-letter value. The next multiplication always kills that value.
-/
set_option autoImplicit false

namespace ProductIntersections.GraphCode
universe u v
variable {V : Type u}

structure Graph (V : Type u) where
  adj : V → V → Prop
  symm : ∀ i j, adj i j → adj j i
  irrefl : ∀ i, ¬ adj i i
  allowed : Nat → V → Prop := fun _ _ => True

structure Key (V : Type u) where
  vertex : V
  level : Nat
  copy : Nat

abbrev cap (i : Key V) := i.level + 3

inductive E (V : Type u)
| seed (marker : Option V) (number : Nat)
| rod (i : Key V) (degreeMinusOne : Nat)
| top (height : Nat)
| two
| sink
open E

def castRod (i : Key V) (a : Nat) : E V :=
  if a+1 < cap i then rod i a else if a+1 = cap i then top (cap i) else sink

noncomputable section
open scoped Classical
variable (G : Graph V)

def mul : Law (E V)
  | seed _ _, seed _ _ => two
  | seed v _, rod i a | rod i a, seed v _ =>
      if a=0 ∧ v ≠ some i.vertex ∧ G.allowed (cap i) i.vertex then two else sink
  | rod i a, rod j b =>
      if i=j then castRod i (a+b+1)
      else if a=0 ∧ b=0 ∧ G.adj i.vertex j.vertex then two else sink
  | _, _ => sink

theorem comm (x y : E V) : mul G x y = mul G y x := by
  cases x <;> cases y <;> try rfl
  rename_i i a j b
  by_cases k : i = j
  · subst j
    simp [mul,Nat.add_comm a b]
  · have sym : G.adj i.vertex j.vertex ↔ G.adj j.vertex i.vertex :=
      ⟨G.symm _ _,G.symm _ _⟩
    simp only [mul,ite_eq_right k,ite_eq_right (Ne.symm k),sym,and_left_comm]

theorem sink_mul (y : E V) : mul G sink y = sink := by cases y <;> rfl
theorem two_mul (y : E V) : mul G two y = sink := by cases y <;> rfl
theorem top_mul (n : Nat) (y : E V) : mul G (top n) y = sink := by cases y <;> rfl

theorem cast_mul (i : Key V) (a b : Nat) :
    mul G (castRod i a) (rod i b) = castRod i (a+b+1) := by
  by_cases p : a+1 < cap i
  · rw [castRod,ite_eq_left p,mul,ite_eq_left rfl]
  have hi : a+b+1+1 > cap i := by omega
  rw [castRod,castRod,ite_eq_right p,ite_eq_right (by omega : ¬a+b+1+1 < cap i),
    ite_eq_right (by omega : ¬a+b+1+1 = cap i)]
  split <;> rfl

theorem nontrivial (x y : E V) (hs : mul G x y ≠ sink) (ht : mul G x y ≠ two) :
    ∃ i a b, x = rod i a ∧ y = rod i b ∧ mul G x y = castRod i (a+b+1) := by
  cases x <;> cases y <;> simp only [mul] at hs ht <;> try contradiction
  · split at hs <;> simp_all
  · split at hs <;> simp_all
  rename_i i a j b
  by_cases e : i=j
  · subst j
    exact ⟨i,a,b,rfl,rfl,by simp [mul]⟩
  rw [ite_eq_right e] at hs ht
  split at hs <;> simp_all

theorem rod_mul_inv (x y : E V) {i : Key V} {a : Nat} (hm : mul G x y = rod i a) :
    ∃ b c, x = rod i b ∧ y = rod i c ∧ a=b+c+1 := by
  obtain ⟨j,b,c,rfl,rfl,s⟩ := nontrivial G x y (by rw [hm]; simp) (by rw [hm]; simp)
  rw [s,castRod] at hm
  split at hm
  · obtain ⟨rfl,rfl⟩ := E.rod.inj hm
    exact ⟨b,c,rfl,rfl,rfl⟩
  split at hm <;> contradiction

theorem triple (x y z : E V) (hs : mul G (mul G x y) z ≠ sink) :
    ∃ i a b c, x = rod i a ∧ y = rod i b ∧ z = rod i c := by
  have ht : mul G x y ≠ two := by intro h; rw [h,two_mul] at hs; contradiction
  have hz : mul G x y ≠ sink := by intro h; rw [h,sink_mul] at hs; contradiction
  obtain ⟨i,a,b,rfl,rfl,e⟩ := nontrivial G x y hz ht
  rw [e,castRod] at hs
  split at hs
  · cases z <;> simp only [mul] at hs <;> try contradiction
    rename_i j c
    simp at hs
    obtain ⟨rfl,_⟩ := hs
    exact ⟨i,a,b,c,rfl,rfl,rfl⟩
  split at hs
  · rw [top_mul] at hs; contradiction
  · rw [sink_mul] at hs; contradiction

theorem triple_eval (i : Key V) (a b c : Nat) :
    mul G (mul G (rod i a) (rod i b)) (rod i c) = castRod i (a+b+c+2) := by
  rw [mul,ite_eq_left rfl,cast_mul,show a+b+1+c+1=a+b+c+2 by omega]

theorem triple_reverse (x y z : E V) (hs : mul G (mul G x y) z ≠ sink) :
    mul G (mul G x y) z = mul G (mul G z y) x := by
  obtain ⟨i,a,b,c,rfl,rfl,rfl⟩ := triple G x y z hs
  rw [triple_eval,triple_eval,show a+b+c+2=c+b+a+2 by omega]

theorem assoc (x y z : E V) : mul G (mul G x y) z = mul G x (mul G y z) := by
  rw [comm G x (mul G y z),comm G y z]
  by_cases p : mul G (mul G x y) z = sink
  · by_cases q : mul G (mul G z y) x = sink
    · exact p.trans q.symm
    · exact (triple_reverse G z y x q).symm
  exact triple_reverse G x y z p

def law : SemigroupOn (E V) := ⟨mul G,assoc G⟩

def Core (L : Family V) : Family (E V)
  | seed none 0 => True
  | seed (some v) 0 => ¬ L v
  | _ => False

def Neutral (n : Nat) : E V := seed none (n+1)
def atom (i : Key V) : E V := rod i 0
def base : E V := seed none 0

variable {G} {L : Family V}

theorem core_pair {x y : E V} (h : Core L x) (k : Core L y) : mul G x y = two := by
  cases x <;> cases y <;> first | rfl | contradiction

theorem core_seed {x : E V} (h : Core L x) : ∃ v, x = seed v 0 := by
  cases x <;> try contradiction
  rename_i v n
  cases n
  · exact ⟨v,rfl⟩
  · cases v <;> contradiction

#print axioms comm
#print axioms assoc
end
end ProductIntersections.GraphCode
