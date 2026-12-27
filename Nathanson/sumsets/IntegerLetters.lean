import FixedLaw
import SumsetIntersections

/-!
Weighted markers in the integers. Letters of the prescribed set cost
one. Markers are kept separate from ordinary letters in a mixed sum.
-/
set_option autoImplicit false
namespace IntegerEncoding
open SumIntersections
open ProductIntersections.Encoding (Tag height)

structure Marker where
  tag : Tag
  val : Int

def weight (t : Tag) := 2*height t+1
abbrev cost (a : Marker) := weight a.tag
def Joint (a b : Marker) := ProductIntersections.Encoding.Compatible a.tag b.tag

theorem weight_ge (t : Tag) : 7 ≤ weight t := by
  cases t <;> simp only [weight,height] <;> omega

theorem self_joint (a : Marker) : Joint a a :=
  ProductIntersections.Encoding.reflexive a.tag

theorem flip_joint {a b : Marker} (p : Joint a b) : Joint b a :=
  ProductIntersections.Encoding.symmetric _ _ p

def mass (L : List Marker) := (L.map cost).sum
def worth (L : List Marker) := (L.map Marker.val).sum
@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem worth_nil : worth [] = 0 := rfl
@[simp] theorem mass_cons (a : Marker) (L : List Marker) :
    mass (a::L) = cost a + mass L := by simp [mass]
@[simp] theorem worth_cons (a : Marker) (L : List Marker) :
    worth (a::L) = a.val + worth L := by simp [worth]
@[simp] theorem mass_append (L R : List Marker) :
    mass (L++R) = mass L + mass R := by simp [mass]
@[simp] theorem worth_append (L R : List Marker) :
    worth (L++R) = worth L + worth R := by simp [worth]

theorem len_le (L : List Marker) : L.length ≤ mass L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    have hi : 7 ≤ cost a := weight_ge _
    rw [List.length_cons,mass_cons]
    omega

abbrev Marked := Marker → Prop

structure Expr (C : Family) (D : Marked) (L : List Marker) (h : Nat) (x : Int) : Prop where
  valid : ∀ a ∈ L, D a
  ordinary : ∃ i t, Fold C i t ∧ i+mass L=h ∧ t+worth L=x

def Mix (C : Family) (D : Marked) (h : Nat) (x : Int) := ∃ L, Expr C D L h x

structure Rigidity (C : Family) (D : Marked) : Prop where
  single : ∀ a, D a → ∀ L, Expr C D L (cost a) a.val → L=[a]
  double : ∀ a b, D a → D b → ¬ Joint a b → ∀ L,
    Expr C D L (cost a + cost b) (a.val+b.val) → L=[a,b] ∨ L=[b,a]

structure Cap (C : Family) (D : Marked) (B : Nat) : Prop where
  letters : ∀ z, C z → z.natAbs ≤ B
  marks : ∀ a, D a → a.val.natAbs ≤ B ∧ cost a ≤ B

variable {C E : Family} {D P : Marked} {L R : List Marker} {h k B : Nat}
    {x y : Int} {a b : Marker}

theorem Expr.nil (D : Marked) (r : Fold C h x) : Expr C D [] h x :=
  ⟨by simp,⟨h,x,r,by simp,by simp⟩⟩

theorem Expr.pure (C : Family) (u : ∀ a ∈ L, D a) : Expr C D L (mass L) (worth L) :=
  ⟨u,⟨0,0,Fold.zero C,by simp,by simp⟩⟩

theorem Expr.one (C : Family) (p : D a) : Expr C D [a] (cost a) a.val :=
  ⟨by simpa,⟨0,0,Fold.zero C,by simp,by simp⟩⟩

theorem Expr.add (r : Expr C D L h x) (s : Expr C D R k y) :
    Expr C D (L++R) (h+k) (x+y) := by
  obtain ⟨i,t,f,e,z⟩ := r.ordinary
  obtain ⟨j,u,g,m,n⟩ := s.ordinary
  exact ⟨fun a p => (List.mem_append.mp p).elim (r.valid a) (s.valid a),
    ⟨i+j,t+u,f.add g,by rw [mass_append]; omega,by rw [worth_append]; omega⟩⟩

theorem Expr.mono (r : Expr C D L h x) (u : ∀ z, C z → E z) (v : ∀ a, D a → P a) :
    Expr E P L h x := by
  obtain ⟨i,t,f,e,z⟩ := r.ordinary
  exact ⟨fun a p => v _ (r.valid a p),⟨i,t,f.mono u,e,z⟩⟩

theorem Expr.budget (r : Expr C D L h x) : mass L ≤ h := by
  obtain ⟨_,_,_,q,_⟩ := r.ordinary
  omega

theorem Expr.cost_zero (r : Expr C D L 0 x) : L = [] ∧ x = 0 := by
  have t := r.budget
  have := len_le L
  have l := List.eq_nil_of_length_eq_zero (show L.length=0 by omega)
  subst L
  obtain ⟨i,v,f,e,z⟩ := r.ordinary
  have k : i=0 := by omega
  subst i
  have := Fold.zero_iff.mp f
  exact ⟨rfl,by simpa [this] using z.symm⟩

theorem Mix.add (r : Mix C D h x) (s : Mix C D k y) : Mix C D (h+k) (x+y) := by
  obtain ⟨_,f⟩ := r
  obtain ⟨_,g⟩ := s
  exact ⟨_,f.add g⟩

theorem Mix.closed (C : Family) (D : Marked) : Compatible (Mix C D) :=
  ⟨fun _ => ⟨fun ⟨_,r⟩ => r.cost_zero.2,fun e => ⟨_,Expr.nil D (Fold.zero_iff.mpr e)⟩⟩,
    fun _ _ _ _ => Mix.add⟩

theorem Cap.worth_bound (p : Cap C D B) (u : ∀ a ∈ L, D a) :
    (worth L).natAbs ≤ mass L * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨f,g⟩ := List.forall_mem_cons.mp u
    have v := (p.marks a f).1
    have le : 0 < cost a := Nat.lt_of_lt_of_le (by decide) (weight_ge _)
    have b := Nat.le_mul_of_pos_left B le
    have m := Int.natAbs_add_le a.val (worth L)
    have j := ih g
    rw [worth_cons,mass_cons,Nat.add_mul]
    omega

theorem Cap.bound (p : Cap C D B) (e : Expr C D L h x) : x.natAbs ≤ h*B := by
  obtain ⟨i,t,f,k,q⟩ := e.ordinary
  have w := p.worth_bound e.valid
  have b := f.abs_le p.letters
  have := Int.natAbs_add_le t (worth L)
  rw [←q,←k,Nat.add_mul]
  omega

theorem Rigidity.hole (r : Rigidity C D) (p : D a) : ¬ Fold C (cost a) a.val := by
  intro f
  have e := r.single a p _ (Expr.nil _ f)
  simp at e

theorem Rigidity.pair_hole (r : Rigidity C D) (p : D a) (t : D b) (bad : ¬ Joint a b) :
    ¬ Fold C (cost a+cost b) (a.val+b.val) := by
  intro f
  have e := r.double a b p t bad _ (Expr.nil _ f)
  simp at e

#print axioms Rigidity.hole
#print axioms Rigidity.pair_hole
end IntegerEncoding
