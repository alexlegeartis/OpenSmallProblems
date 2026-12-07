import UlamTable

namespace OSP.UlamExact
private def t_r4 : Table := #[439804520026,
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
private theorem rows_r4_0 : checkRows (rep 4) t_r4 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r4_4 : checkRows (rep 4) t_r4 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r4_8 : checkRows (rep 4) t_r4 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r4_12 : checkRows (rep 4) t_r4 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r4_16 : checkRows (rep 4) t_r4 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r4_20 : checkRows (rep 4) t_r4 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r4_24 : checkRows (rep 4) t_r4 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r4_28 : checkRows (rep 4) t_r4 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r4_32 : checkRows (rep 4) t_r4 32 36=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r4_36 : checkRows (rep 4) t_r4 36 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r4_40 : checkRows (rep 4) t_r4 40 41=true := by decide +kernel
private theorem rows_r4 : checkRows (rep 4) t_r4 0 ((rep 4).length+1)=true :=
  (join_rows (by decide) (by decide) rows_r4_0 (join_rows (by decide) (by decide) rows_r4_4 (join_rows (by decide) (by decide) rows_r4_8 (join_rows (by decide) (by decide) rows_r4_12 (join_rows (by decide) (by decide) rows_r4_16 (join_rows (by decide) (by decide) rows_r4_20 (join_rows (by decide) (by decide) rows_r4_24 (join_rows (by decide) (by decide) rows_r4_28 (join_rows (by decide) (by decide) rows_r4_32 (join_rows (by decide) (by decide) rows_r4_36 rows_r4_40))))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_r4 : checkSafe (rep 4) t_r4 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r4_0 : checkPrefRange (rep 4) t_r4 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r4_8 : checkPrefRange (rep 4) t_r4 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r4_16 : checkPrefRange (rep 4) t_r4 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r4_24 : checkPrefRange (rep 4) t_r4 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r4_32 : checkPrefRange (rep 4) t_r4 32 40=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r4_40 : checkPrefRange (rep 4) t_r4 40 41=true := by decide +kernel
private theorem pref_r4 : checkPrefixes (rep 4) t_r4 = true := (join_pref (by decide) (by decide) pre_r4_0 (join_pref (by decide) (by decide) pre_r4_8 (join_pref (by decide) (by decide) pre_r4_16 (join_pref (by decide) (by decide) pre_r4_24 (join_pref (by decide) (by decide) pre_r4_32 pre_r4_40)))))
def cert_r4 : Certified (rep 4) := ⟨t_r4,rows_r4,safe_r4,pref_r4⟩
end OSP.UlamExact
