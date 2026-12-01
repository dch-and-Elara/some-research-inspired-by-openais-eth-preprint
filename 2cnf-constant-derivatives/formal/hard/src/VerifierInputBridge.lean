import FixedWitness
import Mathlib.Data.List.OfFn

namespace WidthPaper

abbrev SizedBits := (n : Nat) × (Fin n → Bool)

def toSizedBits (w : Word) : SizedBits := ⟨w.length,w.get⟩
def fromSizedBits (w : SizedBits) : Word := List.ofFn w.2

theorem fromSizedBits_toSizedBits (w : Word) : fromSizedBits (toSizedBits w) = w :=
  List.ofFn_get w

def sizedPair (x : SizedBits) {w : Nat} (payload : Fin w → Bool) : SizedBits :=
  ⟨(x.1+1)+(x.1+w),Fin.addCases (Fin.snoc (fun _ : Fin x.1 => true) false)
      (Fin.append x.2 payload)⟩

theorem fromSizedBits_pair (x : SizedBits) {w : Nat} (payload : Fin w → Bool) :
    fromSizedBits (sizedPair x payload) = pairWord (fromSizedBits x) (List.ofFn payload) := by
  change List.ofFn (Fin.append (Fin.snoc (fun _ : Fin x.1 => true) false)
    (Fin.append x.2 payload)) = _
  simp only [List.ofFn_fin_append,fromSizedBits,pairWord,List.length_ofFn,List.append_assoc]
  rw [List.ofFn_succ']
  simp [List.ofFn_const]

/-- Choose the exact-size witness polynomial in the previous model's
convention, with capacity for the delimiter and all permitted local witnesses. -/
def importedWitnessWidth (C d n : Nat) : Nat := (C*2^d+1)*(n+1)^d

theorem importedWitnessWidth_le (C d : Nat) (x : Word) :
    witnessCapacity C d x + 1 ≤ importedWitnessWidth C d x.length := by
  let n := x.length
  have hbase : n+2 ≤ 2*(n+1) := by omega
  have hpow := Nat.pow_le_pow_left hbase d
  rw [mul_pow] at hpow
  have hp : 1 ≤ (n+1)^d := Nat.pow_pos (by omega)
  change C * (n+2)^d + 1 ≤ (C*2^d+1)*(n+1)^d
  rw [Nat.add_mul,one_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left C hpow) hp

theorem verifier_import_width (p : Program) (C d : Nat) (x : Word) :
    (∃ w, w.length ≤ witnessCapacity C d x ∧
      ∃ t ≤ C*((pairWord x w).length+2)^d,p.Runs (pairWord x w) t [true]) ↔
    ∃ bits : Fin (importedWitnessWidth C d x.length) → Bool,
      ∃ w, unpadWitness (List.ofFn bits) = some w ∧ w.length ≤ witnessCapacity C d x ∧
        ∃ t ≤ C*((pairWord x w).length+2)^d,p.Runs (pairWord x w) t [true] := by
  constructor
  · rintro ⟨w,hw,h⟩
    let W := importedWitnessWidth C d x.length
    have hW : witnessCapacity C d x + 1 ≤ W := importedWitnessWidth_le C d x
    have hp : w.length ≤ W-1 := by omega
    let padded := padWitness (W-1) w
    have hlen : padded.length = W := (padWitness_length hp).trans (by omega)
    let bits : Fin W → Bool := fun i => padded.get ((finCongr hlen.symm) i)
    have hb : List.ofFn bits = padded := by
      apply List.ext_get
      · simp [hlen]
      · intro j hj hk
        simp [bits,List.get_eq_getElem]
    exact ⟨bits,w,hb ▸ unpadWitness_padWitness _ _,hw,h⟩
  · rintro ⟨bits,w,h,hcap,haccept⟩
    exact ⟨w,hcap,haccept⟩

end WidthPaper
