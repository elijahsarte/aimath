"""OpenAI Codex. Exact repricing of the linearized search output."""
from local_spectrum import AG, local, signed_direct, Q

W = [0,6044,8862,6812,1110,3298,3011,-1121]

if __name__ == '__main__':
    assert __debug__
    gain = signed_direct(W)
    extra = local(W)
    print(W, float(extra), float(gain+extra), float(AG/(1+gain+extra)), flush=True)
    assert gain > Q('.00000991384115')
    assert extra > Q('.00000084412277')
    assert gain+extra > Q('.00001075796392')
    assert AG/(1+gain+extra) < Q('.471856577237')
