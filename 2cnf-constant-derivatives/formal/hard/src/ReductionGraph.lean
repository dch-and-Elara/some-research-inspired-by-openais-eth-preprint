import ReductionHelperOrder
import ReductionRectangles
import ReductionFamilies

set_option autoImplicit false

namespace WidthPaper.ReductionComplete

open CNFTrace Crown CrownCompose CNFCompiler Emitter FinalTail Finset

/-- Oriented numeric edges, with the signs retained for the physical clauses. -/
def imageEdge {A : Type} (f : A → Nat) (p : A × A) : RawEdge :=
  positiveEdge (f p.1) (f p.2)

def Presents {A : Type} (f : A → Nat) (E : Finset (A × A)) (es : List RawEdge) : Prop :=
  ∀ e : RawEdge, e ∈ es ↔ ∃ p ∈ E, imageEdge f p = e

theorem imageEdge_swap {A : Type} (f : A → Nat) (a b : A) :
    imageEdge f (a,b) = imageEdge f (b,a) := by
  simp [imageEdge,positiveEdge,Nat.min_comm,Nat.max_comm]

theorem presents_relabel {A B : Type} (e : A ≃ B) (f : B → Nat)
    (E : Finset (A × A)) (es : List RawEdge) :
    Presents (f ∘ e) E es → Presents f (relabelEdges e.toEmbedding E) es := by
  intro h x
  rw [h]
  constructor
  · rintro ⟨⟨a,b⟩,hm,he⟩
    exact ⟨(e a,e b),Finset.mem_map.mpr ⟨_,hm,rfl⟩,he⟩
  · rintro ⟨_,hm,he⟩
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_map.mp hm
    exact ⟨(a,b),hp,he⟩

theorem presents_join {A B : Type} [DecidableEq A] [DecidableEq B]
    {E : Finset (A × A)} {F : Finset (B × B)}
    {es fs : List RawEdge} {u : A → Nat} {v : B → Nat}
    (he : Presents u E es) (hf : Presents v F fs) :
    Presents (Sum.elim u v) (sumEdges E F) (es++fs) := by
  intro e
  rw [List.mem_append,he,hf]
  constructor
  · rintro (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact ⟨(Sum.inl p.1,Sum.inl p.2),mem_union.mpr (Or.inl (mem_map.mpr ⟨p,hp,rfl⟩)),rfl⟩
    · exact ⟨(Sum.inr p.1,Sum.inr p.2),mem_union.mpr (Or.inr (mem_map.mpr ⟨p,hp,rfl⟩)),rfl⟩
  · rintro ⟨p,hp,rfl⟩
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨a,ha,rfl⟩ := mem_map.mp hp
      exact Or.inl ⟨a,ha,rfl⟩
    · obtain ⟨a,ha,rfl⟩ := mem_map.mp hp
      exact Or.inr ⟨a,ha,rfl⟩

theorem presents_path (a n : Nat) :
    Presents (fun i : Fin n => a+i.val) (pathEdges n)
      ((pathPairs a n).map fun (u,v) => positiveEdge u v) := by
  intro e
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨ha,hs,hb⟩ := (pathPairs_iff ..).mp hm
    refine ⟨(⟨u-a,by omega⟩,⟨v-a,by omega⟩),?_ ,?_⟩
    · change (⟨u-a,by omega⟩,⟨v-a,by omega⟩) ∈ pathEdges n
      unfold pathEdges
      simp only [mem_filter,mem_univ,true_and]
      omega
    · have hu : a+(u-a) = u := by omega
      have hv : a+(v-a) = v := by omega
      simp [imageEdge,hu,hv]
  · rintro ⟨⟨u,v⟩,hm,rfl⟩
    have hs : u.val+1 = v.val := (mem_filter.mp hm).2
    exact List.mem_map.mpr ⟨(a+u.val,a+v.val),(pathPairs_iff ..).mpr (by
      have := v.isLt
      omega),rfl⟩

theorem presents_empty {A : Type} (f : A → Nat) :
    Presents f (∅ : Finset (A × A)) [] := by
  simp [Presents]

theorem presents_congr {A : Type} {f g : A → Nat} (h : ∀ a, f a = g a)
    (E : Finset (A × A)) (es : List RawEdge) :
    Presents f E es ↔ Presents g E es := by
  have eq := funext h
  rw [eq]

theorem positive_eval_transfer {A : Type} [Fintype A] [DecidableEq A]
    (x : PathInstance) (f : A ≃ Fin x.n) (E : Finset (A × A))
    (h : Presents (fun i => (f i).val) E (x.clauses.map rawPair))
    (p : x.Positive) (a : Fin x.n → Bool) :
    x.eval a = true ↔ Satisfies (relabelEdges f.toEmbedding E) (CNFCompiler.trueSet a) := by
  simp only [PathInstance.eval,List.all_eq_true]
  constructor
  · intro hy q hq
    obtain ⟨⟨u,v⟩,hv,hq'⟩ := mem_map.mp hq
    have hm := (h (imageEdge (fun i => (f i).val) (u,v))).mpr ⟨(u,v),hv,rfl⟩
    obtain ⟨⟨l,r⟩,hl,he⟩ := List.mem_map.mp hm
    have hh := (p _ hl)
    have hval := hy _ hl
    have Ors : a l.index = true ∨ a r.index = true := by
      change (l.eval a || r.eval a) = true at hval
      have sl : l.sign = true := hh.1
      have sr : r.sign = true := hh.2
      simpa [Literal.eval,sl,sr] using hval
    have he₁ : l.index.val = min (f u).val (f v).val := congrArg (fun b : RawEdge => b.1.1) he
    have he₂ : r.index.val = max (f u).val (f v).val := congrArg (fun b : RawEdge => b.2.1) he
    subst q
    change f u ∈ CNFCompiler.trueSet a ∨ f v ∈ CNFCompiler.trueSet a
    simp only [CNFCompiler.mem_trueSet]
    rcases le_total (f u).val (f v).val with order | order
    · rw [Nat.min_eq_left order] at he₁
      rw [Nat.max_eq_right order] at he₂
      rwa [Fin.ext he₁,Fin.ext he₂] at Ors
    · rw [Nat.min_eq_right order] at he₁
      rw [Nat.max_eq_left order] at he₂
      rw [Fin.ext he₁,Fin.ext he₂] at Ors
      exact Ors.symm
  · intro hy c hc
    obtain ⟨⟨u,v⟩,hv,he⟩ := (h (rawPair c)).mp (List.mem_map.mpr ⟨c,hc,rfl⟩)
    have hr := hy (f u,f v) (mem_map.mpr ⟨(u,v),hv,rfl⟩)
    change f u ∈ CNFCompiler.trueSet a ∨ f v ∈ CNFCompiler.trueSet a at hr
    simp only [CNFCompiler.mem_trueSet] at hr
    have he₁ : min (f u).val (f v).val = c.1.index.val := congrArg (fun b : RawEdge => b.1.1) he
    have he₂ : max (f u).val (f v).val = c.2.index.val := congrArg (fun b : RawEdge => b.2.1) he
    have hi : a c.1.index = true ∨ a c.2.index = true := by
      rcases le_total (f u).val (f v).val with order | order
      · rw [Nat.min_eq_left order] at he₁
        rw [Nat.max_eq_right order] at he₂
        rwa [Fin.ext he₁,Fin.ext he₂] at hr
      · rw [Nat.min_eq_right order] at he₁
        rw [Nat.max_eq_left order] at he₂
        rw [Fin.ext he₁,Fin.ext he₂] at hr
        exact hr.symm
    simpa [Literal.eval,(p c hc).1,(p c hc).2] using hi

theorem yes_of_eval_congr {x y : PathInstance} (hn : x.n = y.n)
    (hk : x.budget = y.budget)
    (he : ∀ a : Fin y.n → Bool, x.eval (a ∘ finCongr hn) = y.eval a)
    (target : ZMod 2) : x.yes target ↔ y.yes target := by
  cases x with
  | mk n cs k bags =>
    cases y with
    | mk n' cs' k' bags' =>
      dsimp only at hn hk
      subst n'
      subst k'
      have he' : ∀ a, PathInstance.eval ⟨n,cs,k,bags⟩ a =
          PathInstance.eval ⟨n,cs',k,bags'⟩ a := by
        intro a
        simpa only [finCongr_refl,Equiv.refl_apply,Function.comp_def] using he a
      simp only [PathInstance.yes,PathInstance.derivative,he']

#print axioms presents_path
#print axioms positive_eval_transfer
#print axioms yes_of_eval_congr

end WidthPaper.ReductionComplete


