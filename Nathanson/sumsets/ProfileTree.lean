import Profiles

/-!
# Closed trees of approximating spectra

A branch records the spectrum, a witness for its analytic definition and
the indices of a descending approximation. Keeping the first two sequences
on the branch ensures that all limiting branches still yield spectra in
the prescribed family. Only the last sequence determines the node labels.
-/
set_option autoImplicit false
namespace Nathanson.Profiles
open ProductIntersections.Encoding (Baire bits cut ev ev_cut length_cut ClosedPair Agree
  cut_ev cut_congr agree_of_cut)

namespace TreeCode
variable {P : Set (Set Nat)} {M : Set Nat}
variable {R : Baire → Baire → Prop} {B : Nat → Set Nat}

def read (x : Baire) : Set Nat := {h | bits x h}

theorem read_surjective (X : Set Nat) : ∃ x, read x = X := by
  classical
  refine ⟨fun n => if n ∈ X then 1 else 0,Set.ext fun h => ?_⟩
  simp [read,bits]

theorem positive (b : Base P M) {X : Set Nat} (p : X ∈ P) : X ⊆ AllPos := by
  intro h t
  exact Nat.pos_of_ne_zero fun e => (b.valid X p).1 (e ▸ t)

/-- A finite list specifies the bits already inspected. All later
positive orders remain in this approximation. -/
def finiteStage (k : Nat) : Set Nat :=
  let v := (Encodable.decode (α := List Nat) k).getD []
  {h | 0 < h ∧ (h ≠ 1 → h < v.length → ev v h ≠ 0)}

theorem finiteStage_cut (x : Baire) (n h : Nat) :
    h ∈ finiteStage (Encodable.encode (cut x n)) ↔ 0 < h ∧ (h ≠ 1 → h < n → h ∈ read x) := by
  simp only [finiteStage,Encodable.encodek,Option.getD_some,Set.mem_ofPred_eq,length_cut]
  refine and_congr_right fun _ => ⟨fun g a l => ?_,fun g a l => ?_⟩
  · change x h ≠ 0
    simpa only [ev_cut x l] using g a l
  · rw [ev_cut x l]
    exact g a l

theorem finiteStage_approximates (b : Base P M) : Approximates P finiteStage := by
  intro X p
  obtain ⟨x,rfl⟩ := read_surjective X
  refine ⟨fun n => Encodable.encode (cut x n),?_,?_,?_⟩
  · intro i j e h t
    obtain ⟨a,d⟩ := (finiteStage_cut x j h).mp t
    exact (finiteStage_cut x i h).mpr ⟨a,fun ne l => d ne (lt_of_lt_of_le l e)⟩
  · intro n h t
    exact (finiteStage_cut x n h).mpr ⟨positive b p t,fun _ _ => t⟩
  · intro n h l t
    by_cases d : h=1
    · exact d.symm ▸ (b.valid _ p).2
    exact ((finiteStage_cut x n h).mp t).2 d l

/-- The three entries at each position are paired into one natural number. -/
def pack (x y f : Baire) : Baire :=
  fun i => Nat.pair (Nat.pair (x i) (y i)) (f i)

def left (z : Baire) : Baire := fun i => ((z i).unpair.1).unpair.1
def right (z : Baire) : Baire := fun i => ((z i).unpair.1).unpair.2
def index (z : Baire) : Baire := fun i => (z i).unpair.2

@[simp] theorem left_pack (x y f : Baire) : left (pack x y f) = x := by
  funext i
  simp [left,pack]
@[simp] theorem right_pack (x y f : Baire) : right (pack x y f) = y := by
  funext i
  simp [right,pack]
@[simp] theorem index_pack (x y f : Baire) : index (pack x y f) = f := by
  funext i
  simp [index,pack]

def Branch (R : Baire → Baire → Prop) (B : Nat → Set Nat) (z : Baire) : Prop :=
  R (left z) (right z) ∧
  (∀ i j, i ≤ j → B (index z j) ⊆ B (index z i)) ∧
  (∀ n, read (left z) ⊆ B (index z n)) ∧
  ∀ n h, h < n → h ∈ B (index z n) → h ∈ read (left z)

theorem branch_exists (a : Approximates P B)
    (e : ∀ x, read x ∈ P ↔ ∃ y, R x y) {X : Set Nat} (p : X ∈ P) :
    ∃ z, Branch R B z ∧ read (left z) = X := by
  obtain ⟨x,rfl⟩ := read_surjective X
  obtain ⟨y,r⟩ := (e x).mp p
  obtain ⟨f,w⟩ := a _ p
  refine ⟨pack x y f,?_,congrArg read (left_pack x y f)⟩
  rw [Branch,left_pack,right_pack,index_pack]
  exact ⟨r,w⟩

theorem read_agree {n : Nat} {z w : Baire} (a : Agree n z w) {h : Nat} (l : h < n) :
    h ∈ read (left z) ↔ h ∈ read (left w) := by
  unfold read bits left
  simp only [Set.mem_ofPred_eq,a h l]

theorem index_agree {n : Nat} {z w : Baire} (a : Agree n z w) {i : Nat} (l : i < n) :
    index z i = index w i := by
  unfold index
  rw [a i l]

/-- The witness relation is closed. Each further constraint can be
checked from finitely many coordinates, including the order being tested. -/
theorem branch_closed (c : ClosedPair R) {z : Baire}
    (p : ∀ n, ∃ w, Agree n z w ∧ Branch R B w) : Branch R B z := by
  refine ⟨?_,?_,?_,?_⟩
  · by_contra e
    obtain ⟨n,g⟩ := c _ _ e
    obtain ⟨w,a,t⟩ := p n
    refine g (left w) (right w) ?_ ?_ t.1
    · intro i l
      unfold left
      rw [a i l]
    · intro i l
      unfold right
      rw [a i l]
  · intro i j l
    obtain ⟨w,a,t⟩ := p (j+1)
    rw [index_agree a (show j < j+1 by omega),index_agree a (show i < j+1 by omega)]
    exact t.2.1 i j l
  · intro n h r
    obtain ⟨w,a,t⟩ := p (n+h+1)
    rw [index_agree a (show n < n+h+1 by omega)]
    exact t.2.2.1 n ((read_agree a (by omega)).mp r)
  · intro n h l r
    obtain ⟨w,a,t⟩ := p (n+1)
    rw [index_agree a (show n < n+1 by omega)] at r
    exact (read_agree a (by omega)).mpr (t.2.2.2 n h l r)

def nodes (R : Baire → Baire → Prop) (B : Nat → Set Nat) : Set (List Nat) :=
  {v | ∃ z n, Branch R B z ∧ v = cut z n}

theorem precut {u : List Nat} {z : Baire} {n : Nat} (p : Pre u (cut z n)) :
    u.length ≤ n ∧ u = cut z u.length := by
  have l := p.1
  rw [length_cut] at l
  refine ⟨l,(cut_ev u).symm.trans (cut_congr ?_)⟩
  intro i t
  have k : i < n := lt_of_lt_of_le t l
  exact (p.2 i t (by rwa [length_cut])).trans (ev_cut z k)

theorem branch_of_nodes (c : ClosedPair R) {z : Baire}
    (p : ∀ n, cut z n ∈ nodes R B) : Branch R B z := by
  apply branch_closed c
  intro n
  obtain ⟨w,m,t,e⟩ := p n
  have l := congrArg List.length e
  simp only [length_cut] at l
  subst m
  exact ⟨w,agree_of_cut e,t⟩

def stamp (B : Nat → Set Nat) (v : List Nat) : Set Nat :=
  match v.length with
  | 0 => AllPos
  | n+1 => B (index (ev v) n)

theorem stamp_zero (B : Nat → Set Nat) (z : Baire) : stamp B (cut z 0) = AllPos := rfl

theorem stamp_succ (B : Nat → Set Nat) (z : Baire) (n : Nat) :
    stamp B (cut z (n+1)) = B (index z n) := by
  simp [stamp,index,ev_cut]

theorem stamp_mono (u : ∀ i, B i ⊆ AllPos) {z : Baire} (r : Branch R B z)
    {m n : Nat} (l : m ≤ n) : stamp B (cut z n) ⊆ stamp B (cut z m) := by
  cases n with
  | zero =>
    have e : m = 0 := by omega
    rw [e]
  | succ i =>
    rw [stamp_succ]
    cases m with
    | zero => exact u _
    | succ j =>
      rw [stamp_succ]
      exact r.2.1 j i (by omega)

theorem stamp_limit {z : Baire} (r : Branch R B z) (q : read (left z) ⊆ AllPos) :
    (⋂ n, stamp B (cut z n)) = read (left z) := by
  ext h
  rw [Set.mem_iInter]
  constructor
  · intro g
    apply r.2.2.2 (h+1) h (by omega)
    rw [←stamp_succ B z (h+1)]
    exact g _
  · intro g n
    cases n with
    | zero => exact q g
    | succ i =>
      rw [stamp_succ]
      exact r.2.2.1 i g

end TreeCode

open TreeCode

/-- The target of a branch belongs to P. A finite label need only
belong to a larger family T that has internal approximations. -/
theorem diagram_exists {P T : Set (Set Nat)} {M N : Set Nat}
    (b : Base P N) (bt : Base T M) (sub : P ⊆ T) (t : Internal T) :
    Nonempty (Diagram P N T) := by
  obtain ⟨B,w,f⟩ := t.2
  have a : Approximates P B := fun X h => f X (sub h)
  have u : ∀ i, B i ⊆ AllPos := fun i => positive bt (w i)
  obtain ⟨R,c,e⟩ := (cantor_equivalence (spectra P)).mpr b.analytic
  change ∀ x, read x ∈ P ↔ ∃ y, R x y at e
  have mem {z : Baire} (r : Branch R B z) : read (left z) ∈ P :=
    (e _).mpr ⟨right z,r.1⟩
  refine ⟨⟨nodes R B,stamp B,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro v _ p ⟨z,n,r,rfl⟩
    exact ⟨z,v.length,r,(precut p).2⟩
  · rintro _ ⟨z,n,r,rfl⟩
    refine (b.lower _ (mem r)).trans ?_
    cases n with
    | zero => exact positive b (mem r)
    | succ i =>
      rw [stamp_succ]
      exact r.2.2.1 i
  · rintro v _ p ⟨z,n,r,rfl⟩
    obtain ⟨l,d⟩ := precut p
    rw [d]
    exact stamp_mono u r l
  · rintro _ ⟨z,n,_,rfl⟩
    cases n with
    | zero => exact t.1
    | succ k =>
      rw [stamp_succ]
      exact w _
  · intro z p
    have r := branch_of_nodes c p
    rw [stamp_limit r (positive b (mem r))]
    exact mem r
  · intro X p
    obtain ⟨z,r,d⟩ := branch_exists a e p
    exact ⟨z,fun n => ⟨z,n,r,rfl⟩,(stamp_limit r (positive b (mem r))).trans d⟩

#print axioms TreeCode.finiteStage_approximates
#print axioms TreeCode.branch_closed
#print axioms diagram_exists
end Nathanson.Profiles
