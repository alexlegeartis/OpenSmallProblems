import UlamTable

namespace OSP.UlamExact
private def t_r1 : Table := #[27487659610,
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
1450,
46,
362,
14,
90,
6,
22,
14,
90,
6,
22,
14,
90,
6,
22,
14,
90,
6,
22,
14,
10,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r1_0 : checkRows (rep 1) t_r1 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r1_4 : checkRows (rep 1) t_r1 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r1_8 : checkRows (rep 1) t_r1 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r1_12 : checkRows (rep 1) t_r1 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r1_16 : checkRows (rep 1) t_r1 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r1_20 : checkRows (rep 1) t_r1 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r1_24 : checkRows (rep 1) t_r1 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r1_28 : checkRows (rep 1) t_r1 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r1_32 : checkRows (rep 1) t_r1 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r1_36 : checkRows (rep 1) t_r1 36 37=true := by decide +kernel
private theorem rows_r1 : checkRows (rep 1) t_r1 0 ((rep 1).length+1)=true :=
  (join_rows (by decide) (by decide) rows_r1_0 (join_rows (by decide) (by decide) rows_r1_4 (join_rows (by decide) (by decide) rows_r1_8 (join_rows (by decide) (by decide) rows_r1_12 (join_rows (by decide) (by decide) rows_r1_16 (join_rows (by decide) (by decide) rows_r1_20 (join_rows (by decide) (by decide) rows_r1_24 (join_rows (by decide) (by decide) rows_r1_28 (join_rows (by decide) (by decide) rows_r1_32 rows_r1_36)))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_r1 : checkSafe (rep 1) t_r1 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r1_0 : checkPrefRange (rep 1) t_r1 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r1_8 : checkPrefRange (rep 1) t_r1 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r1_16 : checkPrefRange (rep 1) t_r1 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r1_24 : checkPrefRange (rep 1) t_r1 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r1_32 : checkPrefRange (rep 1) t_r1 32 37=true := by decide +kernel
private theorem pref_r1 : checkPrefixes (rep 1) t_r1 = true := (join_pref (by decide) (by decide) pre_r1_0 (join_pref (by decide) (by decide) pre_r1_8 (join_pref (by decide) (by decide) pre_r1_16 (join_pref (by decide) (by decide) pre_r1_24 pre_r1_32))))
def cert_r1 : Certified (rep 1) := ⟨t_r1,rows_r1,safe_r1,pref_r1⟩
end OSP.UlamExact
