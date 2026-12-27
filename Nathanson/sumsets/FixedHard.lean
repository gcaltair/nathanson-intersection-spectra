import Diagonal
import TreeReduction

/-!
No Borel classification of the target sets of orders is possible in
general, even when the ambient countable commutative semigroup, singleton
intersection and (in Problem 2) infinite type of indices are all fixed.
-/
set_option autoImplicit false
namespace ProductIntersections.Encoding
open GraphCode Tag E
universe v

theorem num_bound (v : List Nat) : v.length ≤ num v := by
  unfold num
  induction v with
  | nil => exact Nat.le_refl _
  | cons a v ih =>
    rw [List.length_cons,General.listCode]
    have := code_ge (id a) (General.listCode id v)
    omega

theorem tags_hard : Hard TagTest := by
  intro P d
  obtain ⟨T,t⟩ := analytic_iff_prefix.mp d
  let tree (x : Baire) (v : List Nat) := T (cut x v.length) v
  refine ⟨fun x => target (tree x),?_,?_⟩
  · intro n x y h
    have g (u w : Baire) (q : Agree n u w) : target (tree u) n → target (tree w) n := by
      rintro (e|e|⟨v,e,a⟩)
      · exact .inl e
      · exact .inr (.inl e)
      · have k := num_bound v
        have b := cut_congr (q.short (show v.length ≤ n by omega))
        exact .inr (.inr ⟨v,e,by unfold tree; rw [←b]; exact a⟩)
    exact ⟨g x y h,g y x fun i z => (h i z).symm⟩
  · intro x
    rw [target_iff,t]
    simp only [HasPath,tree,length_cut]

theorem hard_of_tags {R : Family (Family Nat)} (e : ∀ X, R X ↔ TagTest X) : Hard R := by
  rw [show R=TagTest from funext fun X => propext (e X)]
  exact tags_hard

theorem hard_two {Q : Type v} (q : General.InfiniteType Q) :
    Hard (General.InFamily Q fixed point) := hard_of_tags fun _ => fixed_two q

theorem hard_six : Hard (InFamily fixed point) := hard_of_tags fun _ => fixed_six

theorem nonBorel_two {Q : Type v} (q : General.InfiniteType Q) :
    ¬ SpectrumBorel (General.InFamily Q fixed point) := (hard_two q).nonBorel

theorem nonBorel_six : ¬ SpectrumBorel (InFamily fixed point) := hard_six.nonBorel

def tagNum : Tag → Nat
| request v => 2*num v
| ban n => 2*n+1

def vertexNum (v : V) := code (tagNum v.1) v.2

def markerNum : Option V → Nat
| none => 0
| some v => vertexNum v + 1

def keyNum (k : Key V) := code (vertexNum k.vertex) (code k.level k.copy)

def elementNum : S → Nat
| seed m n => code 0 (code (markerNum m) n)
| rod k a => code 1 (code (keyNum k) a)
| top h => code 2 h
| two => code 3 0
| sink => code 4 0

theorem code_same {a b c d : Nat} : code a b = code c d ↔ a=c ∧ b=d :=
  ⟨code_inj,fun ⟨r,s⟩ => by rw [r,s]⟩

theorem tag_inj : Function.Injective tagNum := by
  intro a b
  cases a <;> cases b <;> simp only [tagNum,Tag.request.injEq,Tag.ban.injEq]
  · exact fun _ => num_injective (by omega)
  all_goals omega

theorem vertex_inj : Function.Injective vertexNum := by
  rintro ⟨v,n⟩ ⟨w,m⟩ r
  obtain ⟨e,f⟩ := code_inj r
  exact Prod.ext (tag_inj e) f

theorem marker_inj : Function.Injective markerNum := by
  intro a b
  cases a <;> cases b <;> simp [markerNum]
  exact fun e => vertex_inj e

theorem key_inj : Function.Injective keyNum := by
  rintro ⟨v,n,i⟩ ⟨w,m,j⟩
  simp only [keyNum,code_same,Key.mk.injEq]
  exact fun e => ⟨vertex_inj e.1,e.2⟩

theorem element_inj : Function.Injective elementNum := by
  intro a b
  cases a <;> cases b <;> simp [elementNum,code_same]
  · exact fun e f => ⟨marker_inj e,f⟩
  · exact fun e f => ⟨key_inj e,f⟩

theorem countably_infinite : (∃ g : S → Nat, Function.Injective g) ∧ General.InfiniteType S := by
  refine ⟨⟨_,element_inj⟩,fun F => ?_⟩
  obtain ⟨z,_,u⟩ := General.infinite_range (f:=fun n => (top n : S)) (fun _ _ => E.top.inj) F
  exact ⟨z,trivial,u⟩

#print axioms nonBorel_two
#print axioms nonBorel_six
#print axioms countably_infinite
end ProductIntersections.Encoding
