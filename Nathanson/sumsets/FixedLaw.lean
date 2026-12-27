import GraphClassification
import PrefixData

/-! One countably infinite commutative law, one singleton core.
The two spectrum families coincide for this example.
-/
set_option autoImplicit false
namespace ProductIntersections.Encoding
open GraphCode
universe v

inductive Tag
| request (v : List Nat)
| ban (j : Nat)
open Tag

def height : Tag → Nat
| request v => 2*v.length+3
| ban j => 2*j+4

def Compatible : Tag → Tag → Prop
| request v, request w => Consistent v w
| request v, ban j | ban j, request v => num v ≠ j
| ban _, ban _ => True

theorem reflexive (v : Tag) : Compatible v v := by
  cases v
  · exact fun i _ _ => rfl
  · trivial

theorem symmetric (v w : Tag) (t : Compatible v w) : Compatible w v := by
  cases v <;> cases w <;> try exact t
  exact fun i a b => (t i b a).symm

abbrev V := Tag × Nat
abbrev S := E V
def d : V := (ban 0,0)

def graph : Graph V where
  adj i j := i.2 ≠ j.2 ∧ Compatible i.1 j.1
  symm _ _ a := ⟨Ne.symm a.1,symmetric _ _ a.2⟩
  irrefl _ a := a.1 rfl
  allowed h i := height i.1 = h

noncomputable def fixed : SemigroupOn S := law graph
def point : Family S := fun z => z = base

theorem core_eq : Core (fun _ : V => True) = point := by
  funext x
  apply propext
  constructor
  · intro c
    obtain ⟨v,rfl⟩ := core_seed c
    cases v
    · rfl
    · exact False.elim (c trivial)
  · rintro rfl
    trivial

def Selected (X : Nat → Prop) : Prop :=
  ∃ a : Nat → Tag, (∀ h, Late X h → height (a h) = h) ∧
    ∀ h k, Late X h → Late X k → Compatible (a h) (a k)

def TagTest (X : Nat → Prop) := ¬ X 0 ∧ X 1 ∧ (X 2 → Selected X)

variable {X : Nat → Prop} {Q : Type v}

theorem choose_tags {A : Q → Family S}
    (r : General.Realizes fixed.op point X A) : TagTest X := by
  refine ⟨(sanity r).1,(sanity r).2,fun p => ?_⟩
  rw [←core_eq] at r
  obtain ⟨f,legal,edges⟩ := read_indexed (G:=graph) d r p
  refine ⟨fun h => (f h).1,fun h a => (legal h a).2,fun h k a b => ?_⟩
  by_cases t : h = k
  · subst k
    exact reflexive _
  exact (edges h k a b t).2

theorem make_stream (p : TagTest X) :
    ∃ f : Nat → V, Plan graph (fun _ => True) X (stream X f) := by
  by_cases t : X 2
  · obtain ⟨a,legal,rel⟩ := p.2.2 t
    refine ⟨fun n => (a (task n+3),n),stream_plan (fun _ => ⟨?_,?_⟩)⟩
    · exact fun n u => ⟨trivial,legal _ ⟨by omega,u⟩⟩
    · exact fun n m u v w => ⟨w,rel _ _ ⟨by omega,u⟩ ⟨by omega,v⟩⟩
  exact ⟨fun _ => d,stream_plan (fun u => False.elim (t u))⟩

theorem fixed_two (q : General.InfiniteType Q) :
    General.InFamily Q fixed point X ↔ TagTest X := by
  constructor
  · rintro ⟨_,_,r⟩
    exact choose_tags r
  · intro p
    obtain ⟨_,s⟩ := make_stream p
    rw [←core_eq]
    exact s.indexed q p.1 p.2.1

theorem fixed_six : InFamily fixed point X ↔ TagTest X := by
  constructor
  · rintro ⟨A,_,c,w⟩
    exact choose_tags (A:=A) ⟨fun z => (c z).symm,w⟩
  · intro p
    obtain ⟨_,s⟩ := make_stream p
    rw [←core_eq]
    exact s.chain (stream_dec _ _) p.1 p.2.1

theorem fixed_comm (x y : S) : fixed.op x y = fixed.op y x := comm graph x y

#print axioms core_eq
#print axioms fixed_comm
#print axioms fixed_two
#print axioms fixed_six
end ProductIntersections.Encoding
