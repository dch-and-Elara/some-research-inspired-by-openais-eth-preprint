import PhysicalScheduler
import RegisterCopy
namespace WidthPaper.ReadTwo.Complete.PhysicalScheduler
open StackBlocks
open BodyMachine (signedField signedClause signedStream)
set_option autoImplicit false
set_option maxHeartbeats 3000000

def projectState (r : Bank Word) (w out : Word) : Bank Word :=
  StackBlocks.set (StackBlocks.set r saved w) other out

private def copyDigit := fixed [(saved,.pop),(other,.push true)] ++ moveTop saved other
private def closeField := fixed [(saved,.pop),(other,.push false)]
private def readKey := pop saved ++ pop saved ++ loop (one saved) copyDigit ++ closeField
private def projectBody := branch (one saved) readKey (pop saved)

private theorem tagStep (r : Bank Word) (b : Bool) (bs out : Word) :
    Exec (fixed [(saved,.pop),(other,.push b)]) (projectState r (b::bs) out) 1
      (projectState r bs (b::out)) := by
  have h := exe_atom (fun _ => writes [(saved,.pop),(other,.push b)]) (projectState r (b::bs) out)
  convert h using 2
  funext k
  fin_cases k <;> rfl

private theorem dropStep (r : Bank Word) (b : Bool) (bs out : Word) :
    Exec (pop saved) (projectState r (b::bs) out) 1 (projectState r bs out) := by
  have h := pop_spec (projectState r (b::bs) out) saved
  have eq : StackBlocks.set (projectState r (b::bs) out) saved bs = projectState r bs out := by funext k; fin_cases k <;> rfl
  exact eq ▸ h

private theorem digitStep (r : Bank Word) (b : Bool) (bs out : Word) :
    Exec copyDigit (projectState r (true::b::bs) out) 2 (projectState r bs (b::true::out)) := by
  have oneStep := tagStep r true (b::bs) out
  have next := moveTop_spec (projectState r (b::bs) (true::out)) saved other (by decide) b bs rfl
  have eq : StackBlocks.set (StackBlocks.set (projectState r (b::bs) (true::out)) saved bs) other (b::true::out) = projectState r bs (b::true::out) := by funext k; fin_cases k <;> rfl
  rw [← eq]
  exact exe_append oneStep next

private theorem copyField (r : Bank Word) (key tail out : Word) :
    Exec (loop (one saved) copyDigit ++ closeField)
      (projectState r (StackLookup.field key++tail) out) (4*key.length+2)
      (projectState r tail ((StackLookup.field key).reverse++out)) := by
  have loopField (k acc : Word) : Exec (loop (one saved) copyDigit)
      (projectState r (StackLookup.field k++tail) acc) (4*k.length+1)
      (projectState r (false::tail) (((StackLookup.field k).dropLast).reverse++acc)) := by
    induction k generalizing acc with
    | nil => exact exe_stop _ _ _ rfl
    | cons b bs ih =>
      let w := StackLookup.field bs++tail
      have h := exe_again (one saved) copyDigit (r := projectState r (true::b::w) acc) rfl
        (digitStep r b w acc) (ih (b::true::acc))
      have ne : StackLookup.field bs ≠ [] := by cases bs <;> simp [StackLookup.field]
      simpa [w,StackLookup.field,List.dropLast_cons_of_ne_nil ne,List.reverse_cons,List.append_assoc,
        Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
  have f : StackLookup.field key = (StackLookup.field key).dropLast++[false] := by
    induction key with
    | nil => rfl
    | cons b bs ih =>
      have ne : StackLookup.field bs ≠ [] := by cases bs <;> simp [StackLookup.field]
      simpa [StackLookup.field,List.dropLast_cons_of_ne_nil ne] using congrArg (fun w => true::b::w) ih
  have e := exe_append (loopField key out) (tagStep r false tail _)
  have rev := congrArg List.reverse f
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append] at rev
  change Exec _ _ _ (projectState r tail ((StackLookup.field key).reverse++out))
  nth_rw 1 [rev]
  exact e

private def fields (xs : List (Option NumLiteral)) : Word :=
  xs.flatMap fun l => l.elim [false] signedField
private def keyFields (xs : List (Option NumLiteral)) : Word :=
  xs.flatMap fun l => l.elim [] (fun v => StackLookup.field v.2)

private theorem keySize (w : Word) : (StackLookup.field w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [StackLookup.field,ih]; omega

private theorem project_tokens (r : Bank Word) (xs : List (Option NumLiteral)) (acc : Word) :
    ∃ t ≤ 10*(fields xs).length+1, Exec (loop (occupied saved) projectBody)
      (projectState r (fields xs) acc) t (projectState r [] ((keyFields xs).reverse++acc)) := by
  induction xs generalizing acc with
  | nil => exact ⟨1,by decide,exe_stop _ _ _ rfl⟩
  | cons l ls ih =>
    cases l with
    | none =>
      obtain ⟨t,ht,rest⟩ := ih acc
      let w := fields ls
      have drop := exe_no (one saved) readKey (pop saved) (r := projectState r (false::w) acc)
        rfl (dropStep r false w acc)
      exact ⟨1+(1+1)+1+t,by change _ ≤ 10*((fields ls).length+1)+1; omega,
        exe_again _ _ rfl drop rest⟩
    | some l =>
      obtain ⟨sign,key⟩ := l
      let w := fields ls
      let v := StackLookup.field key++w
      have read : Exec readKey (projectState r (true::sign::v) acc) (1+(1+(4*key.length+2)))
          (projectState r w ((StackLookup.field key).reverse++acc)) := by
        unfold readKey
        simp only [List.append_assoc]
        exact exe_append (dropStep r true (sign::v) acc) (exe_append (dropStep r sign v acc) (copyField r key w acc))
      have oneLit := exe_yes (one saved) readKey (pop saved) (r := projectState r (true::sign::v) acc) rfl read
      obtain ⟨t,ht,rest⟩ := ih ((StackLookup.field key).reverse++acc)
      have run := exe_again (occupied saved) projectBody (r := projectState r (true::sign::v) acc) rfl oneLit rest
      have size := keySize key
      refine ⟨1+(1+(1+(1+(4*key.length+2)))+1)+1+t,?_,?_⟩
      · change _ ≤ 10*((true::sign::(StackLookup.field key++fields ls)).length)+1
        simp only [List.length_cons,List.length_append,size]
        exact (show 1+(1+(1+(1+(4*key.length+2)))+1)+1+t ≤ _ by omega)
      · simpa [keyFields,fields,w,v,signedField,List.reverse_append,List.append_assoc] using run

private def tokensOf (cs : List NumClause) : List (Option NumLiteral) :=
  cs.flatMap fun c => c.map some ++ [none]

private theorem tokens_forms (cs : List NumClause) :
    fields (tokensOf cs) = signedStream cs ∧ keyFields (tokensOf cs) = OccurrenceBank.keysWord (keysOf cs) := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨a,b⟩ := ih
    simp [fields,keyFields,tokensOf,signedStream,signedClause,OccurrenceBank.keysWord,keysOf,List.append_assoc] at *
    exact ⟨by rw [a]; simp [List.flatMap_map],by rw [b]; simp [List.flatMap_map]⟩

private theorem keys_le (xs : List (Option NumLiteral)) : (keyFields xs).length ≤ (fields xs).length := by
  induction xs with
  | nil => rfl
  | cons l xs ih =>
    cases l <;> simp only [fields,keyFields,List.flatMap_cons,Option.elim,signedField,List.length_cons,
      List.length_append,List.length_nil] at ih ⊢ <;> omega

theorem occurrence_size (cs : List NumClause) :
    (OccurrenceBank.keysWord (keysOf cs)).length ≤ (signedStream cs).length := by
  have h := keys_le (tokensOf cs)
  rwa [(tokens_forms cs).1,(tokens_forms cs).2] at h

/-- The projection keeps the actual pending stream and all other caller
registers, writing only the ordered, duplicate-preserving key stream. -/
theorem project_occurrences (cs : List NumClause) (r : Bank Word)
    (hs : r src = signedStream cs) (he : r saved = []) (ha : r other = [])
    (ht : r tmp = []) (hq : r query = []) :
    ∃ t ≤ 19*(signedStream cs).length+4, Exec prepareKeys r t
      (StackBlocks.set r query (OccurrenceBank.keysWord (keysOf cs))) := by
  let xs := tokensOf cs
  let keys := OccurrenceBank.keysWord (keysOf cs)
  have ⟨shape,ks⟩ := tokens_forms cs
  obtain ⟨v,hv,project⟩ := project_tokens r xs []
  change fields xs = signedStream cs at shape
  change keyFields xs = keys at ks
  rw [shape,ks,List.append_nil] at project
  rw [shape] at hv
  have first := duplicate_spec r src tmp saved (by decide) (by decide) (by decide) ht
  have eq : projectState r (signedStream cs) [] = StackBlocks.set r saved (signedStream cs) := by
    funext j
    by_cases jo : j = other
    · subst j; simpa [projectState,StackBlocks.set,Function.update_of_ne,show other ≠ saved by decide] using ha.symm
    · simp [projectState,StackBlocks.set,Function.update_of_ne,jo]
  rw [eq] at project
  rw [hs,he,List.append_nil] at first
  let s := projectState r [] keys.reverse
  have so : s other = keys.reverse := rfl
  have sq : s query = [] := hq
  have last := reverse_spec s other query (by decide)
  rw [so,sq,List.length_reverse,List.reverse_reverse,List.append_nil] at last
  have fin : StackBlocks.set (StackBlocks.set s other []) query keys = StackBlocks.set r query keys := by
    funext j
    by_cases jq : j = query
    · subst j; simp [StackBlocks.set]
    by_cases jo : j = other
    · subst j; simp [StackBlocks.set,Function.update_of_ne,jq,ha]
    by_cases js : j = saved
    · subst j; simp [s,projectState,StackBlocks.set,Function.update_of_ne,jq,jo,he]
    · simp [s,projectState,StackBlocks.set,Function.update_of_ne,jq,jo,js]
  rw [fin] at last
  have size := keys_le xs
  rw [shape,ks] at size
  exact ⟨_,by omega,exe_append (exe_append first project) last⟩

#print axioms project_occurrences
end WidthPaper.ReadTwo.Complete.PhysicalScheduler
