import HereditarySections

/-!
With one binary choice of a failed order at each pair 8n+11, 8n+15,
and fixed background at 4j+9, the sections run through all analytic
families of subsets of ℕ, including the empty one.
-/
set_option autoImplicit false
namespace IntegerEncoding
open ProductIntersections.Encoding
universe v

def side (F : Bits) (i : Nat) := if i%2=0 then F (i/2) else ¬ F (i/2)

theorem side_even (F : Bits) (i : Nat) : side F (2*i) ↔ F i := by
  unfold side
  rw [ite_eq_left (by omega),show 2*i/2=i by omega]

theorem side_odd (F : Bits) (i : Nat) : side F (2*i+1) ↔ ¬ F i := by
  unfold side
  rw [ite_eq_right (by omega),show (2*i+1)/2=i by omega]

theorem side_nonempty (F : Bits) : ∃ i, side F i := by
  by_cases p : F 0
  · exact ⟨_,(side_even F 0).mpr p⟩
  · exact ⟨_,(side_odd F 0).mpr p⟩

theorem antichain {F G : Bits} (p : ∀ i, side F i → side G i) : F = G := by
  funext i
  apply propext
  exact ⟨fun u => (side_even G i).mp (p _ ((side_even F i).mpr u)),
    fun v => Classical.byContradiction fun w =>
      (side_odd G i).mp (p _ ((side_odd F i).mpr w)) v⟩

def MatchSide (R : Baire → Baire → Prop) (H : Bits) (z : Baire) :=
  ∀ i, H i → side (bits (left z)) i ∧ R (left z) (right z)

theorem side_close {R : Baire → Baire → Prop} (c : ClosedPair R) :
    ClosedPair (fun x z => MatchSide R (bits x) z) := by
  intro x z e
  obtain ⟨i,f⟩ := Classical.not_forall.mp e
  have hi : bits x i := Classical.byContradiction fun k => f fun t => False.elim (k t)
  by_cases g : R (left z) (right z)
  · refine ⟨i+1,fun y w a b r => f fun _ => ⟨?_,g⟩⟩
    have v : bits y i := by unfold bits; rw [← a i (by omega)]; exact hi
    have k := (r i v).1
    unfold side bits left at k ⊢
    rwa [b (2*(i/2)) (by omega)]
  · obtain ⟨n,u⟩ := c (left z) (right z) g
    refine ⟨i+2*n+1,fun y w a b r => ?_⟩
    have v : bits y i := by unfold bits; rw [← a i (by omega)]; exact hi
    exact u (left w) (right w) (fun j l => b _ (by omega)) (fun j l => b _ (by omega))
      (r i v).2

theorem side_extension {P : Bits → Prop} (p : SpectrumAnalytic P) :
    ∃ U, HereditaryAnalytic U ∧ ∀ F, P F ↔ U (side F) := by
  classical
  obtain ⟨R,c,e⟩ := p
  let U (H : Bits) := ∃ z, MatchSide R H z
  refine ⟨U,⟨⟨_,side_close c,fun _ => Iff.rfl⟩,
    ⟨fun _ => 0,fun _ f => False.elim f⟩,?_⟩,?_⟩
  · rintro _ _ u ⟨z,a⟩
    exact ⟨z,fun i t => a i (u i t)⟩
  intro F
  constructor
  · intro g
    let x : Baire := fun n => if F n then 1 else 0
    have eq : bits x = F := by funext i; apply propext; simp [bits,x]
    obtain ⟨y,r⟩ := (e x).mp (by change P (bits x); rwa [eq])
    refine ⟨join x y,?_⟩
    intro i h
    rw [left_join,right_join,eq]
    exact ⟨h,r⟩
  · rintro ⟨z,f⟩
    have g := antichain (F:=F) (G:=bits (left z)) (fun i t => (f i t).1)
    obtain ⟨i,t⟩ := side_nonempty F
    rw [g]
    exact (e _).mpr ⟨_,(f i t).2⟩

theorem trace_side_analytic (B : Bits) :
    SpectrumAnalytic (fun F => Trace B (side F)) := by
  classical
  let f : Baire → Baire := fun x i => if side (bits x) i then 1 else 0
  have prefix_ok : PreservesPrefixes f := by
    intro n x y h i u
    unfold f side bits
    rw [h (i/2) (by omega)]
  apply (Analytic.pull (trace_class B).analytic prefix_ok).congr
  intro x
  have eq : bits (f x) = side (bits x) := by
    funext i
    apply propext
    simp [bits,f]
  change Trace B (bits (f x)) ↔ Trace B (side (bits x))
  rw [eq]

theorem universal_sections (P : Bits → Prop) :
    SpectrumAnalytic P ↔ ∃ B, ∀ F, P F ↔
      ProductIntersections.InFamily addition core (orders B (side F)) := by
  constructor
  · intro p
    obtain ⟨U,u,f⟩ := side_extension p
    obtain ⟨B,e⟩ := (hereditary_sections U).mp u
    exact ⟨B,fun F => (f F).trans (e _)⟩
  · rintro ⟨B,p⟩
    have v : P = (fun F => Trace B (side F)) :=
      funext fun F => propext ((p F).trans (integers_six.trans section_test))
    rw [v]
    exact trace_side_analytic B

theorem universal_indexed {Q : Type v} (q : ProductIntersections.General.InfiniteType Q)
    (P : Bits → Prop) :
    SpectrumAnalytic P ↔ ∃ B, ∀ F, P F ↔
      ProductIntersections.General.InFamily Q addition core (orders B (side F)) := by
  rw [universal_sections P]
  exact exists_congr fun _ => forall_congr' fun _ =>
    iff_congr Iff.rfl (integers_six.trans (integers_two q).symm)

#print axioms universal_sections
#print axioms universal_indexed
end IntegerEncoding
