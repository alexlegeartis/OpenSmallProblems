import UlamTable

namespace OSP.UlamExact
private def t_r3 : Table := #[1717855834,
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
10,
6,
2,
0]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r3_0 : checkRows (rep 3) t_r3 0 4=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r3_4 : checkRows (rep 3) t_r3 4 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r3_8 : checkRows (rep 3) t_r3 8 12=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r3_12 : checkRows (rep 3) t_r3 12 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r3_16 : checkRows (rep 3) t_r3 16 20=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r3_20 : checkRows (rep 3) t_r3 20 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r3_24 : checkRows (rep 3) t_r3 24 28=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r3_28 : checkRows (rep 3) t_r3 28 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem rows_r3_32 : checkRows (rep 3) t_r3 32 33=true := by decide +kernel
private theorem rows_r3 : checkRows (rep 3) t_r3 0 ((rep 3).length+1)=true :=
  (join_rows (by decide) (by decide) rows_r3_0 (join_rows (by decide) (by decide) rows_r3_4 (join_rows (by decide) (by decide) rows_r3_8 (join_rows (by decide) (by decide) rows_r3_12 (join_rows (by decide) (by decide) rows_r3_16 (join_rows (by decide) (by decide) rows_r3_20 (join_rows (by decide) (by decide) rows_r3_24 (join_rows (by decide) (by decide) rows_r3_28 rows_r3_32))))))))
set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem safe_r3 : checkSafe (rep 3) t_r3 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r3_0 : checkPrefRange (rep 3) t_r3 0 8=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r3_8 : checkPrefRange (rep 3) t_r3 8 16=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r3_16 : checkPrefRange (rep 3) t_r3 16 24=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r3_24 : checkPrefRange (rep 3) t_r3 24 32=true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem pre_r3_32 : checkPrefRange (rep 3) t_r3 32 33=true := by decide +kernel
private theorem pref_r3 : checkPrefixes (rep 3) t_r3 = true := (join_pref (by decide) (by decide) pre_r3_0 (join_pref (by decide) (by decide) pre_r3_8 (join_pref (by decide) (by decide) pre_r3_16 (join_pref (by decide) (by decide) pre_r3_24 pre_r3_32))))
def cert_r3 : Certified (rep 3) := ⟨t_r3,rows_r3,safe_r3,pref_r3⟩
end OSP.UlamExact
