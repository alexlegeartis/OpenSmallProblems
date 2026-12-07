import UlamTable

namespace OSP.UlamExact
private def t_r2 : Table := #[112581400618586,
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
10,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_0 : checkRows (rep 2) t_r2 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_4 : checkRows (rep 2) t_r2 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_8 : checkRows (rep 2) t_r2 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_12 : checkRows (rep 2) t_r2 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_16 : checkRows (rep 2) t_r2 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_20 : checkRows (rep 2) t_r2 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_24 : checkRows (rep 2) t_r2 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_28 : checkRows (rep 2) t_r2 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_32 : checkRows (rep 2) t_r2 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_36 : checkRows (rep 2) t_r2 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_40 : checkRows (rep 2) t_r2 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_44 : checkRows (rep 2) t_r2 44 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r2_48 : checkRows (rep 2) t_r2 48 49=true := by decide +kernel
private theorem rows_r2 : checkRows (rep 2) t_r2 0 ((rep 2).length+1)=true :=
  (join_rows (by decide) (by decide) rows_r2_0 (join_rows (by decide) (by decide) rows_r2_4 (join_rows (by decide) (by decide) rows_r2_8 (join_rows (by decide) (by decide) rows_r2_12 (join_rows (by decide) (by decide) rows_r2_16 (join_rows (by decide) (by decide) rows_r2_20 (join_rows (by decide) (by decide) rows_r2_24 (join_rows (by decide) (by decide) rows_r2_28 (join_rows (by decide) (by decide) rows_r2_32 (join_rows (by decide) (by decide) rows_r2_36 (join_rows (by decide) (by decide) rows_r2_40 (join_rows (by decide) (by decide) rows_r2_44 rows_r2_48))))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_r2 : checkSafe (rep 2) t_r2 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r2_0 : checkPrefRange (rep 2) t_r2 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r2_8 : checkPrefRange (rep 2) t_r2 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r2_16 : checkPrefRange (rep 2) t_r2 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r2_24 : checkPrefRange (rep 2) t_r2 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r2_32 : checkPrefRange (rep 2) t_r2 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r2_40 : checkPrefRange (rep 2) t_r2 40 48=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r2_48 : checkPrefRange (rep 2) t_r2 48 49=true := by decide +kernel
private theorem pref_r2 : checkPrefixes (rep 2) t_r2 = true := (join_pref (by decide) (by decide) pre_r2_0 (join_pref (by decide) (by decide) pre_r2_8 (join_pref (by decide) (by decide) pre_r2_16 (join_pref (by decide) (by decide) pre_r2_24 (join_pref (by decide) (by decide) pre_r2_32 (join_pref (by decide) (by decide) pre_r2_40 pre_r2_48))))))
def cert_r2 : Certified (rep 2) := ⟨t_r2,rows_r2,safe_r2,pref_r2⟩
end OSP.UlamExact
