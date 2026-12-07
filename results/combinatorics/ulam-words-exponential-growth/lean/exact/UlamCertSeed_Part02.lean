import UlamTable

namespace OSP.UlamExact
private def t_seed : Table := #[2385498,
86,
46,
362,
14,
90,
6,
22,
14,
1370,
6,
342,
174,
426,
46,
106,
14,
26,
6,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_seed_0 : checkRows (S) t_seed 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_seed_4 : checkRows (S) t_seed 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_seed_8 : checkRows (S) t_seed 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_seed_12 : checkRows (S) t_seed 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_seed_16 : checkRows (S) t_seed 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_seed_20 : checkRows (S) t_seed 20 22=true := by decide +kernel
private theorem rows_seed : checkRows (S) t_seed 0 ((S).length+1)=true :=
  (join_rows (by decide) (by decide) rows_seed_0 (join_rows (by decide) (by decide) rows_seed_4 (join_rows (by decide) (by decide) rows_seed_8 (join_rows (by decide) (by decide) rows_seed_12 (join_rows (by decide) (by decide) rows_seed_16 rows_seed_20)))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_seed : checkSafe (S) t_seed = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_seed_0 : checkPrefRange (S) t_seed 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_seed_8 : checkPrefRange (S) t_seed 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_seed_16 : checkPrefRange (S) t_seed 16 22=true := by decide +kernel
private theorem pref_seed : checkPrefixes (S) t_seed = true := (join_pref (by decide) (by decide) pre_seed_0 (join_pref (by decide) (by decide) pre_seed_8 pre_seed_16))
def cert_seed : Certified (S) := ⟨t_seed,rows_seed,safe_seed,pref_seed⟩
end OSP.UlamExact
