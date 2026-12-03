module

public import Hadamard.Certificates.PartitionSieve.Chunk00
public import Hadamard.Certificates.PartitionSieve.Chunk01
public import Hadamard.Certificates.PartitionSieve.Chunk02
public import Hadamard.Certificates.PartitionSieve.Chunk03
public import Hadamard.Certificates.PartitionSieve.Chunk04
public import Hadamard.Certificates.PartitionSieve.Chunk05
public import Hadamard.Certificates.PartitionSieve.Chunk06
public import Hadamard.Certificates.PartitionSieve.Chunk07
public import Hadamard.Certificates.PartitionSieve.Chunk08
public import Hadamard.Certificates.PartitionSieve.Chunk09
public import Hadamard.Certificates.PartitionSieve.Chunk10
public import Hadamard.Certificates.PartitionSieve.Chunk11
public import Hadamard.Certificates.PartitionSieve.Chunk12
@[expose] public section

namespace Hadamard

def sieveRows23 : List (List ℕ × ℕ) := sieveRows00 ++ sieveRows01 ++ sieveRows02 ++ sieveRows03 ++ sieveRows04 ++ sieveRows05 ++ sieveRows06 ++ sieveRows07 ++ sieveRows08 ++ sieveRows09 ++ sieveRows10 ++ sieveRows11 ++ sieveRows12

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem sieveRows23_complete : (sieveRows23.map Prod.fst) = sortedParts 23 23 1 := by
  decide +kernel

theorem sieveRows23_checked : sieveRows23.all (fun pr => decide (scalarSieveOK23 pr.1 pr.2)) = true := by
  simp [sieveRows23, List.all_append, sieveRows00_checked, sieveRows01_checked, sieveRows02_checked, sieveRows03_checked, sieveRows04_checked, sieveRows05_checked, sieveRows06_checked, sieveRows07_checked, sieveRows08_checked, sieveRows09_checked, sieveRows10_checked, sieveRows11_checked, sieveRows12_checked]

theorem sorted_partition23_square_sieve (p : List ℕ) (d : ℕ)
    (hord : OrderedParts 1 p) (hsum : p.sum = 23)
    (hd : blockModel 23 p = (2^22*(d : ℚ))^2) (hlarge : 662671875 < d) :
    p ∈ excludedSizes23 := by
  have hlen : p.length ≤ 23 := by
    rw [← hsum]
    exact orderedParts_length_le_sum 1 p (by decide) hord
  have hp := sortedParts_complete 23 23 1 p (by decide) hord hsum hlen
  rw [← sieveRows23_complete] at hp
  obtain ⟨pr, hpr, he⟩ := List.mem_map.mp hp
  have hc := List.all_eq_true.mp sieveRows23_checked pr hpr
  have hh : scalarSieveOK23 pr.1 pr.2 := of_decide_eq_true hc
  rw [he] at hh
  exact scalarSieveOK23_sound hh hd hlarge

end Hadamard
