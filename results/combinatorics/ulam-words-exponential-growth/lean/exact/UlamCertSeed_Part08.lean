import UlamTable

namespace OSP.UlamExact
private def t_r5 : Table := #[7028284352090,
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
10,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r5_0 : checkRows (rep 5) t_r5 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r5_4 : checkRows (rep 5) t_r5 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r5_8 : checkRows (rep 5) t_r5 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r5_12 : checkRows (rep 5) t_r5 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r5_16 : checkRows (rep 5) t_r5 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r5_20 : checkRows (rep 5) t_r5 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r5_24 : checkRows (rep 5) t_r5 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r5_28 : checkRows (rep 5) t_r5 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r5_32 : checkRows (rep 5) t_r5 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r5_36 : checkRows (rep 5) t_r5 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r5_40 : checkRows (rep 5) t_r5 40 44=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r5_44 : checkRows (rep 5) t_r5 44 45=true := by decide +kernel
private theorem rows_r5 : checkRows (rep 5) t_r5 0 ((rep 5).length+1)=true :=
  (join_rows (by decide) (by decide) rows_r5_0 (join_rows (by decide) (by decide) rows_r5_4 (join_rows (by decide) (by decide) rows_r5_8 (join_rows (by decide) (by decide) rows_r5_12 (join_rows (by decide) (by decide) rows_r5_16 (join_rows (by decide) (by decide) rows_r5_20 (join_rows (by decide) (by decide) rows_r5_24 (join_rows (by decide) (by decide) rows_r5_28 (join_rows (by decide) (by decide) rows_r5_32 (join_rows (by decide) (by decide) rows_r5_36 (join_rows (by decide) (by decide) rows_r5_40 rows_r5_44)))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_r5 : checkSafe (rep 5) t_r5 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r5_0 : checkPrefRange (rep 5) t_r5 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r5_8 : checkPrefRange (rep 5) t_r5 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r5_16 : checkPrefRange (rep 5) t_r5 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r5_24 : checkPrefRange (rep 5) t_r5 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r5_32 : checkPrefRange (rep 5) t_r5 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r5_40 : checkPrefRange (rep 5) t_r5 40 45=true := by decide +kernel
private theorem pref_r5 : checkPrefixes (rep 5) t_r5 = true := (join_pref (by decide) (by decide) pre_r5_0 (join_pref (by decide) (by decide) pre_r5_8 (join_pref (by decide) (by decide) pre_r5_16 (join_pref (by decide) (by decide) pre_r5_24 (join_pref (by decide) (by decide) pre_r5_32 pre_r5_40)))))
def cert_r5 : Certified (rep 5) := ⟨t_r5,rows_r5,safe_r5,pref_r5⟩
end OSP.UlamExact
